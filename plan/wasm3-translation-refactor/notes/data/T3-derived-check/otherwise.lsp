; T3 L2: the literal check variant of Step_read against the derived one, on
; one well-formed configuration where two rules apply and the second has
; the premise `otherwise`:
;   (REF.I31_NUM 5) (BR_ON_CAST 0 (REF ANY) (REF I31))
; br_on_cast-succeed applies (the reference has type REF I31), so the step
; is ref (BR 0). br_on_cast-fail (`otherwise`) gives ref.
; Run from translate/, both outputs certified:
;   $ACL2 < ../plan/wasm3-translation-refactor/notes/data/T3-derived-check/otherwise.lsp
; Expected lines:
;   OTHERWISE well-formed (T T)
;   OTHERWISE computed today (((:REF.I31_NUM 5) (:BR 0))) idiom (((:REF.I31_NUM 5) (:BR 0)))
;   OTHERWISE check of the first rule's result: today T idiom T
;   OTHERWISE check of the otherwise rule's result: today T idiom NIL
(include-book "gen/wasm-3.0/wasm3")
(include-book "gen/wasm-3.0-idiom/wasm3")
(defconst *s* '(:%rec (:tags) (:globals) (:mems) (:tables) (:funcs) (:datas) (:elems)
                      (:structs) (:arrays) (:exns)))
(defconst *mi* '(:%rec (:types) (:tags) (:globals) (:mems) (:tables) (:funcs) (:datas)
                       (:elems) (:exports)))
(defconst *f* (list :%rec (cons :locals nil) (cons :module *mi*)))
(defconst *c* (list :|%;%| (list :|%;%| *s* *f*)
                    '((:ref.i31_num 5) (:br_on_cast 0 (:ref nil (:any)) (:ref nil (:i31))))))
(defconst *first* '((:ref.i31_num 5) (:br 0)))
(defconst *other* '((:ref.i31_num 5)))
(value-triple (cw "OTHERWISE well-formed ~x0~%" (list (w3t::config-p *c*) (w3s::config-p *c*))))
(value-triple (cw "OTHERWISE computed today ~x0 idiom ~x1~%"
                  (w3t::step_read/split *c*) (w3s::step_read/split *c*)))
(value-triple (cw "OTHERWISE check of the first rule's result: today ~x0 idiom ~x1~%"
                  (w3t::step_read *c* *first*) (w3s::step_read *c* *first*)))
(value-triple (cw "OTHERWISE check of the otherwise rule's result: today ~x0 idiom ~x1~%"
                  (w3t::step_read *c* *other*) (w3s::step_read *c* *other*)))
