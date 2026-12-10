; Each recognizer NAME-P of the idiom output (W3S, gen/wasm-3.0-idiom/wasm3),
; where the FTY type of a sum, product or record now defines it, against
; today's generated one (W3T, gen/wasm-3.0/wasm3) on sample values built from
; the IL (plan/wasm3-translation-refactor T3 S3b; T3-fty-types/compare.lsp
; with the recognizers' new home). Leaves and aliases keep the generated
; recognizer and are compared too.
; Run from translate/, both books certified:
;   acl2 < ../plan/wasm3-translation-refactor/notes/data/T3-fty-guards/compare.lsp
; Samples per type: the IL candidates the type's generated recognizer accepts
; (up to 12), each case's candidates unfiltered (up to 30, for a sum or a
; product), mutants of both (the last field dropped, an extra field, an
; improper end) and nil, 7, (:no-such-tag), (:%rec).
(set-ld-error-action (quote (:exit 1)) state)
(ld "package.lsp")
(include-book "il2acl2/fty")
(include-book "gen/wasm-3.0/wasm3")
(include-book "gen/wasm-3.0-idiom/wasm3")
(in-package "IL2ACL2")
(program)
(set-state-ok t)
(defun mutants (v)
  (if (consp v) (list (butlast v 1) (append v (list 0)) (append v 7)) nil))
(defun all-mutants (vs) (if (endp vs) nil (append (mutants (car vs)) (all-mutants (cdr vs)))))
(defun case-samples (cs cx state)
  (if (endp cs) (mv nil state)
    (let* ((c (car cs)) (fs (case-fields (case-binds c) nil nil cx)))
      (mv-let (fc state) (field-cands fs cx state)
        (let ((vs (if (atom-free-p (second c)) (product fc 30)
                    (cons-each (tag-kw (second c)) (product fc 30)))))
          (mv-let (rest state) (case-samples (cdr cs) cx state)
            (mv (append (take-n 30 vs) (all-mutants (take-n 3 vs)) rest) state)))))))
(defun type-samples (id cx state)
  (mv-let (vs memo state) (cands-typ id 4 nil cx state)
    (declare (ignore memo))
    (mv-let (cvs state)
      (if (member-eq (typ-kind id cx) '(:sum :prod))
          (case-samples (cdr (typ-deftyp id cx)) cx state)
        (mv nil state))
      (mv (remove-duplicates-equal
           (append vs cvs (all-mutants (take-n 4 vs)) (list nil 7 '(:no-such-tag) '(:%rec))))
          state))))
; an evaluation error on either side counts as a disagreement
(defun run-pred (f v state)
  (mv-let (erp r state) (trans-eval (list f (list 'quote v)) 'compare state t)
    (mv (if erp :error (and (cdr r) t)) state)))
(defun cmp-vals (f g vs acc diff state)
  ;; (mv accepted disagreements state)
  (if (endp vs) (mv acc diff state)
    (mv-let (a state) (run-pred f (car vs) state)
      (mv-let (b state) (run-pred g (car vs) state)
        (cmp-vals f g (cdr vs) (if (eq a t) (1+ acc) acc)
                  (if (and (equal a b) (not (eq a :error))) diff (cons (list (car vs) a b) diff)) state)))))
(defun cmp-types (ids cx tot acc bad n state)
  (if (endp ids) (mv (list :types n :values tot :accepted acc :disagree bad) state)
    (let ((id (car ids)))
      (if (eq (typ-kind id cx) :params) (cmp-types (cdr ids) cx tot acc bad n state)
        (mv-let (vs state) (type-samples id cx state)
          (let* ((f (intern$ (tbl-name :typ id cx) "W3S"))
                 (g (intern$ (tbl-name :typ id cx) "W3T"))
                 ;; FTY's: a fixing function of the type's name exists
                 ;; FTY's: the recognizer has FTY's inline fixing function NAME-FIX$INLINE
                 (fty (or (function-symbolp (intern$ (concatenate 'string (typ-base id cx) "-FIX$INLINE") "W3S") (w state))
                          (function-symbolp (intern$ (concatenate 'string (typ-base id cx) "^R-FIX$INLINE") "W3S") (w state)))))
            (mv-let (a d state) (cmp-vals f g vs 0 nil state)
              (prog2$ (cw "~s0 ~x1 ~x2 ~x3 values, ~x4 accepted, ~x5 disagree~%" id (typ-kind id cx) (if fty :fty-type :generated-recognizer) (len vs) a (len d))
                      (cmp-types (cdr ids) cx (+ tot (len vs)) (+ acc a) (append (take-n 3 d) bad)
                                 (1+ n) state)))))))))
(mv-let (erp forms hints state) (read-il "il/wasm-3.0.il.sexp" state)
  (declare (ignore erp))
  (mv-let (erp cfg state) (read-il-file "config/wasm-3.0.lsp" state)
    (declare (ignore erp))
    (mv-let (rt-files rt-book state) (rt-files-for "3.0" state)
     (declare (ignore rt-book))
    (mv-let (erp rt-names state) (rt-defined-names rt-files nil state)
      (declare (ignore erp))
      (let* ((prep (phase1-prep forms hints (car cfg) rt-names))
             (cx (third prep))
             (cx (acons :witness-pkg "W3T" cx))
             (cx (cx-put :aux nil (cx-put :n 0 (cx-put :tparams nil cx))))
             (cx (cx-put :fty-real (strip-cars (cx-get :typ-defs cx)) cx)))
        (mv-let (r state) (cmp-types (concat-all (typ-units (first prep))) cx 0 0 nil 0 state)
          (prog2$ (cw "~%RESULT ~x0~%" r) (mv nil :done state))))))))
(good-bye 0)
