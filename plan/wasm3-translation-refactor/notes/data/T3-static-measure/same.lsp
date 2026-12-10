; T3 L4: Step without its run-time size tests is the Step with them.
; From translate/, in the dev shell, with gen/wasm-3.0-idiom certified:
;   $ACL2 < ../plan/wasm3-translation-refactor/notes/data/T3-static-measure/same.lsp
; old-clique.lsp is the Step clique of the output before L4 (commit 4093d1a),
; every size test in place, its six functions renamed with ^X.
(include-book "gen/wasm-3.0-idiom/wasm3")
(include-book "tools/flag" :dir :system)
(in-package "W3S")
(acl2::set-bogus-mutual-recursion-ok t)
(acl2::ld "../plan/wasm3-translation-refactor/notes/data/T3-static-measure/old-clique.lsp" :ld-error-action :error)
(defthm nth-2 (equal (nth 2 x) (caddr x)))
(acl2::make-flag flag-step^x step/search21^x
  :hints (("Goal" :in-theory (union-theories (theory 'acl2::ground-zero)
       '(wrt::%om-o< wrt::%om-o-p wrt::%om3-o< wrt::%om3-o-p (:type-prescription wrt::%size))))))
(defthm-flag-step^x
  (defthm search21-same
    (implies (and (integerp %t9) (<= %k %t9) (true-listp %t6) (< %t9 (acl2::len %t6)) (equal %t6 (nth 2 %a0)))
             (equal (step/search21^x %k %lo %hi %t6 %t9 z %a0) (step/search21 %k %lo %hi %t6 %t9 z %a0)))
    :flag step/search21^x
    :hints ('(:expand ((:free (l) (step/search21^x %k %lo %hi l %t9 z %a0)) (:free (l) (step/search21 %k %lo %hi l %t9 z %a0))))))
  (defthm ctxt-instrs-same (equal (step/r-ctxt-instrs^x %a0) (step/r-ctxt-instrs %a0)) :flag step/r-ctxt-instrs^x
    :hints ('(:expand ((step/r-ctxt-instrs^x %a0) (step/r-ctxt-instrs %a0)))))
  (defthm ctxt-label-same (equal (step/r-ctxt-label^x %a0) (step/r-ctxt-label %a0)) :flag step/r-ctxt-label^x
    :hints ('(:expand ((step/r-ctxt-label^x %a0) (step/r-ctxt-label %a0)))))
  (defthm ctxt-handler-same (equal (step/r-ctxt-handler^x %a0) (step/r-ctxt-handler %a0)) :flag step/r-ctxt-handler^x
    :hints ('(:expand ((step/r-ctxt-handler^x %a0) (step/r-ctxt-handler %a0)))))
  (defthm ctxt-frame-same (equal (step/r-ctxt-frame^x %a0) (step/r-ctxt-frame %a0)) :flag step/r-ctxt-frame^x
    :hints ('(:expand ((step/r-ctxt-frame^x %a0) (step/r-ctxt-frame %a0)))))
  (defthm step-same (equal (step^x %a0) (step %a0)) :flag step^x
    :hints ('(:expand ((step^x %a0) (step %a0)))))
  :hints (("Goal" :in-theory (union-theories
       (set-difference-theories (theory 'acl2::ground-zero) '((:definition take) (:definition nthcdr) (:definition acl2::len)))
       '(nth-2 %take-0 %nthcdr-0 (:type-prescription wrt::%size) (:type-prescription step/prefix7)
         %size-car %size-cdr %size-split-1 %size-split-0 (:executable-counterpart step/match13)
         flag-step^x-equivalences (:induction flag-step^x))))))
(defthm same-is-proved (equal (step^x %a0) (step %a0))
  :hints (("Goal" :in-theory nil :use step-same)))
