; Packages for the SpecTec -> ACL2 translation (guide: il2acl2/README.md).
; Deliberately independent of kestrel/wasm/portcullis and the WASM package.
(in-package "ACL2")

; The translator itself.
(defpkg "IL2ACL2" *acl2-exports*)

; The hand-written runtime (rt/), shared by every spec version. The generated package (W3T) imports the
; names rt/ defines.
(defpkg "WRT" *acl2-exports*)
