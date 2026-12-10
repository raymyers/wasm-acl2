; License: MIT. See the file LICENSE at the top of the repository.
;
; E7, part 3 of the design in notes/E6-list-machine.md: every rule
; function that does not touch memory ignores memory 0's byte list. The
; stobj machine keeps the bytes in an array and gives these rules a store
; with no bytes; this book is the fact that makes that equal to the list
; machine. One lemma per rule function, generated from the relation bodies
; and tried with (:or ...); a rule whose lemma does not prove prints
; FRAME-FAILED in the certification output.
(in-package "WE")
(include-book "../machine/machine")
; records: the spec's %GET-FIELD / %PUT-FIELD are alist operations (the seven
; lemmas that were stated here, V0 of plan2.md)
(include-book "../lib/records")

; the store as the specification reads it: STORE-FIELDS-P, and the typed
; accessors in terms of %GET-FIELD
(include-book "../lib/store")

; --- the store with memory 0's bytes replaced -------------------------------

(defun put-mem0-bytes (s b)
  (let ((mems (wrt::%get-field s :mems)))
    (if (consp mems)
        (wrt::%put-field s :mems (cons (wrt::%put-field (car mems) :bytes b) (cdr mems)))
      s)))

(defun put-z-bytes (z b)                ; z = (:|%;%| store frame)
  (list :|%;%| (put-mem0-bytes (cadr z) b) (caddr z)))

(defun put-result-bytes (r b)           ; a step rule's result: (list config)
  (if (consp r)
      (list (list :|%;%| (put-z-bytes (cadr (car r)) b) (caddr (car r))))
    r))

; --- the generated lemmas ----------------------------------------------------

(defun memory-rule-p (fn)                ; the rules that read or write the bytes
  (declare (xargs :mode :program))
  (let ((id (rule-id fn)))
    (or (search "LOAD" id) (search "STORE" id) (search "MEMORY." id))))

; Two attempts per rule: with the record operations closed (the rules of
; lib/store apply: the typed accessors of the store), then with them open
; (the rules of lib/records apply).
(defun frame-lemma (fn kind)
  (declare (xargs :mode :program))
  (let* ((name (intern-in-package-of-symbol
                (concatenate 'string (symbol-name fn) "-IGNORES-BYTES") 'we::here))
         (stmt (if (eq kind :read)
                   `(implies (store-fields-p (cadr z))
                             (equal (,fn (list :|%;%| (put-z-bytes z b) l))
                                    (,fn (list :|%;%| (put-z-bytes z nil) l))))
                 `(implies (and (consp (wrt::%get-field (cadr z) :mems)) (true-listp z) (equal (len z) 3)
                                (store-fields-p (cadr z)))
                           (equal (,fn (list :|%;%| (put-z-bytes z b) l))
                                  (put-result-bytes (,fn (list :|%;%| (put-z-bytes z nil) l)) b))))))
    `(make-event
      '(:or (defthm ,name ,stmt
              :hints (("Goal" :in-theory (e/d (,fn) (wrt::%get-field wrt::%put-field))
                              :do-not-induct t)))
            (defthm ,name ,stmt
              :hints (("Goal" :in-theory (enable ,fn store-fields-p fields-are) :do-not-induct t)))
            (value-triple (cw "FRAME-FAILED ~x0~%" ',fn))))))

; Rules whose frame lemma does not prove with this library: they read a
; type or a function through the store (casts, ref.test, return_call_ref)
; or call the host (H). Left out here, so that the book stays fast; the two
; host-call rules are needed for group H.
(defconst *frame-not-yet*
  '(w3t::step_read/split/r-br_on_cast-succeed w3t::step_read/split/r-br_on_cast_fail-succeed
    w3t::step_read/split/r-return_call_ref-frame-addr w3t::step_read/split/r-ref.test-true
    w3t::step_read/split/r-ref.cast-succeed w3t::step/r-call_ref-hostfunc-res
    w3t::step/r-call_ref-hostfunc-div))

; The opcodes of D5 (E1 census): only their rules, and the rules of the
; control entries, get a frame lemma here. Rules outside D5 (GC, tables,
; segments) are not needed by the engine; table.grow alone took 1,152 s.
(defconst *d5-opcodes*
  '(:unreachable :nop :drop :select :ifelse :block :loop :br :br_if :br_table :return
    :call :call_indirect :call_ref :local.get :local.set :local.tee :global.get :global.set
    :load :store :memory.size :memory.grow :memory.copy :memory.fill
    :unop :binop :testop :relop :cvtop :try_table :throw :throw_ref :table.get :ref.cast))

(defun d5-rule-p (fn)
  (declare (xargs :mode :program))
  (let ((place (rule-place fn)))
    (or (not (and (consp place) (eq (car place) :op)))
        (member-eq (cadr place) *d5-opcodes*))))

(defun frame-lemmas (rules)
  (declare (xargs :mode :program))
  (cond ((endp rules) nil)
        ((or (eq (rule-kind (car rules)) :pure) (memory-rule-p (car rules))
             (member-eq (car rules) *frame-not-yet*) (not (d5-rule-p (car rules))))
         (frame-lemmas (cdr rules)))
        (t (cons (frame-lemma (car rules) (rule-kind (car rules))) (frame-lemmas (cdr rules))))))

(make-event `(progn ,@(frame-lemmas *step-rules*)))

; Every lemma above is tried with a fallback that prints FRAME-FAILED, so
; that one hard rule does not stop the book. The fast machine applies a rule
; without the bytes exactly when FRAME-SAFE-RULES (fast.lisp) lists it, and
; that list does not look at which lemmas were proved. So a lemma that is
; missing here (a failed or an interrupted proof) must stop certification.
(defun frame-lemmas-missing (rules wrld)
  (declare (xargs :mode :program))
  (cond ((endp rules) nil)
        ((or (eq (rule-kind (car rules)) :pure) (memory-rule-p (car rules))
             (member-eq (car rules) *frame-not-yet*) (not (d5-rule-p (car rules))))
         (frame-lemmas-missing (cdr rules) wrld))
        ((getpropc (intern-in-package-of-symbol
                    (concatenate 'string (symbol-name (car rules)) "-IGNORES-BYTES") 'we::here)
                   'acl2::theorem nil wrld)
         (frame-lemmas-missing (cdr rules) wrld))
        (t (cons (car rules) (frame-lemmas-missing (cdr rules) wrld)))))

(make-event
 (let ((missing (frame-lemmas-missing *step-rules* (w state))))
   (if missing
       (er soft 'frame-lemmas "No frame lemma was proved for ~x0." missing)
     (value '(value-triple :all-frame-lemmas-proved)))))
