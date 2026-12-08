; Support for the generated equality theorems of the FTY prototype
; (plan/wasm3-translation-refactor T1): each FTY recognizer EQUAL to the
; generated one. The generated recognizers check a list with a helper per
; use (W3T::SUBTYPE-P/ITER0, ...), named by the translator; these macros find
; the helpers by their bodies, at certification time, and prove each equal
; to its FTY counterpart.

(in-package "ACL2")

(include-book "tools/flag" :dir :system)

(program)
(set-state-ok t)

; The W3T functions of one argument: (name formal body), body untranslated
; to its stored (translated) form.
(defun w3t-fns-1 (wrld acc)
  (cond ((endp wrld) acc)
        ((and (eq (cadr (car wrld)) 'unnormalized-body)
              (equal (symbol-package-name (car (car wrld))) "W3T")
              (not (assoc-eq (car (car wrld)) acc)))
         (let* ((fn (car (car wrld)))
                (formals (getpropc fn 'formals nil wrld)))
           (w3t-fns-1 (cdr wrld)
                      (if (and (consp formals) (null (cdr formals))
                               (eq (getpropc fn 'unnormalized-body nil wrld) (cddr (car wrld))))
                          (cons (list fn (car formals) (cddr (car wrld))) acc)
                        acc))))
        (t (w3t-fns-1 (cdr wrld) acc))))

(defun w3t-fns (wrld) (w3t-fns-1 wrld nil))

(defun null-test-p (x v)
  (or (equal x (list 'null v))
      (equal x (list 'eq v ''nil))
      (equal x (list 'equal v ''nil))))

; ELT if BODY is "a true list of ELT": (if (atom v) (null v) (if (elt (car v))
; (self (cdr v)) 'nil)).
(defun list-of-elt (self v body)
  (and (consp body) (eq (car body) 'if)
       (equal (cadr body) (list 'atom v))
       (null-test-p (caddr body) v)
       (let ((e (cadddr body)))
         (and (consp e) (eq (car e) 'if)
              (consp (cadr e)) (symbolp (car (cadr e)))
              (equal (cdr (cadr e)) (list (list 'car v)))
              (equal (caddr e) (list self (list 'cdr v)))
              (equal (cadddr e) ''nil)
              (car (cadr e))))))

(defun w3t-lists-of (elt fns)
  (cond ((endp fns) nil)
        ((eq (list-of-elt (first (car fns)) (second (car fns)) (third (car fns))) elt)
         (cons (first (car fns)) (w3t-lists-of elt (cdr fns))))
        (t (w3t-lists-of elt (cdr fns)))))

(defun list-thms (gs fty-list-p)
  (if (endp gs) nil
    (let ((x (intern-in-package-of-symbol "X" fty-list-p)))
      (cons `(defthm ,(intern-in-package-of-symbol
                       (concatenate 'string (symbol-name (car gs)) "-IS-" (symbol-name fty-list-p))
                       fty-list-p)
               (equal (,(car gs) ,x) (,fty-list-p ,x))
               :hints (("Goal" :induct (len ,x) :in-theory (enable ,(car gs) ,fty-list-p))))
            (list-thms (cdr gs) fty-list-p)))))

; Every W3T helper that is a true list of W3T-ELT-P equals FTY-LIST-P (the
; element recognizers must already be proved equal).
(defmacro w3t-lists-equal (fty-list-p w3t-elt-p)
  `(make-event
    (let ((gs (w3t-lists-of ',w3t-elt-p (w3t-fns (w state)))))
      (if (endp gs)
          (er soft 'w3t-lists-equal "No W3T list of ~x0 found." ',w3t-elt-p)
        (value (cons 'progn (list-thms gs ',fty-list-p)))))))

; A helper the generator compiled for a :require (AUX) is the same
; definition as a W3T helper, up to its name and formal: find it.
(defun subst-syms (alist x)
  (cond ((symbolp x) (let ((p (assoc-eq x alist))) (if p (cdr p) x)))
        ((atom x) x)
        ((eq (car x) 'quote) x)
        (t (cons (subst-syms alist (car x)) (subst-syms alist (cdr x))))))

; Equal trees, a symbol matching any symbol of the same name (the helper's
; bound variables are in W3F, the W3T helper's in W3T).
(defun same-up-to-pkg (x y)
  (cond ((and (symbolp x) (symbolp y)) (equal (symbol-name x) (symbol-name y)))
        ((or (atom x) (atom y)) (equal x y))
        ((eq (car x) 'quote) (equal x y))
        (t (and (same-up-to-pkg (car x) (car y)) (same-up-to-pkg (cdr x) (cdr y))))))

(defun same-as-aux (aux f body fns)
  (cond ((endp fns) nil)
        ((same-up-to-pkg (subst-syms (list (cons aux (first (car fns))) (cons f (second (car fns)))) body)
                         (third (car fns)))
         (first (car fns)))
        (t (same-as-aux aux f body (cdr fns)))))

(defun aux-equal-w3t-fn (aux state)
  (let* ((wrld (w state))
         (f (car (getpropc aux 'formals nil wrld)))
         (g (same-as-aux aux f (getpropc aux 'unnormalized-body nil wrld) (w3t-fns wrld)))
         (x (intern-in-package-of-symbol "X" aux)))
    (if (null g)
        (er soft 'aux-equal-w3t "No W3T helper has the definition of ~x0." aux)
      (value (list 'defthm
                   (intern-in-package-of-symbol
                    (concatenate 'string (symbol-name g) "-IS-" (symbol-name aux)) aux)
                   (list 'equal (list g x) (list aux x))
                   :hints (list (list "Goal" :induct (list aux x)
                                      :in-theory (list 'enable g aux))))))))

(defmacro aux-equal-w3t (aux)
  (list 'make-event (list 'aux-equal-w3t-fn (list 'quote aux) 'state)))

; A mutually recursive FTY group (deftypes): one flag theorem, inducting on
; FTY's clique (its recursion has one case per kind; the generated clique's
; has one per path through its disjunction, 472 for instr). TYPES are
; (fty-p w3t-p), LISTS (fty-list-p w3t-elt-p); each list theorem is the
; conjunction over the W3T helpers that check such a list. ENABLES are
; FTY recognizers the group's recognizers call that are not in the clique
; (a split variant's families).
(defun sym+ (sym str) (intern-in-package-of-symbol (concatenate 'string (symbol-name sym) str) sym))

(defun clique-type-thms (types x)
  (if (endp types) nil
    (cons (list 'defthm (sym+ (first (car types)) "-IS-W3T")
                (list 'equal (list (second (car types)) x) (list (first (car types)) x))
                :flag (first (car types)))
          (clique-type-thms (cdr types) x))))

(defun equal-each (gs p x)
  (if (endp gs) nil
    (cons (list 'equal (list (car gs) x) (list p x)) (equal-each (cdr gs) p x))))

(defun clique-list-thms (lists fns x)
  (if (endp lists) nil
    (let ((gs (w3t-lists-of (second (car lists)) fns)))
      (cons (list 'defthm (sym+ (first (car lists)) "-IS-W3T")
                  (cons 'and (or (equal-each gs (first (car lists)) x) '(t)))
                  :flag (first (car lists)))
            (clique-list-thms (cdr lists) fns x)))))

(defun all-w3t-lists (lists fns)
  (if (endp lists) nil
    (append (w3t-lists-of (second (car lists)) fns) (all-w3t-lists (cdr lists) fns))))

(defun calls-on (fns x)
  (if (endp fns) nil (cons (list (car fns) x) (calls-on (cdr fns) x))))

; A split variant (T1 option 2): the clique's sum dispatches on FAMFN of
; the tag to FAMILIES, each (fty-p tags), the k-th taking TAGS, which FAMFN
; maps to k. Per family, three lemmas:
;   - FAMFN = k means the tag is one of TAGS (FAMFN opened: a CASE);
;   - on TAGS the W3T recognizer is the family's (non-recursive) one. The
;     hypothesis is an OR of tag equalities, so the goal splits on each tag
;     first, as the unsplit sum's proof does; with MEMBER-EQUAL instead,
;     the VEC family did not finish in 10 minutes. Both recognizers are
;     opened once by :expand: with the family's enabled instead, one VEC
;     case (VUNOP) ran out of a 30 s limit; opened once it takes 0.4 s;
;   - the two together, the form the flag proof uses.
; Stating the second with FAMFN instead took over 10 minutes for the VEC
; family, opened or closed. The flag proof keeps the families and FAMFN
; closed and opens the W3T sum only once a goal is stable (the recursive
; cases): opening everything at once did not finish in 40 minutes.
(defun equal-one-of (v tags)
  (if (endp tags) nil
    (cons (list 'equal v (list 'quote (car tags))) (equal-one-of v (cdr tags)))))

(defun family-thms (families k famfn w3t-p x)
  (if (endp families) nil
    (let* ((f (first (car families))) (tags (second (car families)))
           (tag-thm (sym+ f "-TAGS")) (on-tags (sym+ f "-IS-W3T-ON-TAGS"))
           (kk (intern-in-package-of-symbol "K" famfn)))
      (append
       (list (list 'defthm tag-thm
                   (list 'implies (list 'equal (list famfn kk) k)
                         (cons 'or (equal-one-of kk tags)))
                   :hints (list (list "Goal" :in-theory (list 'enable famfn)))
                   :rule-classes nil)
             (list 'defthm on-tags
                   (list 'implies (list 'and (list 'consp x)
                                        (cons 'or (equal-one-of (list 'car x) tags)))
                         (list 'equal (list w3t-p x) (list f x)))
                   :hints (list (list "Goal" :in-theory (list 'disable f w3t-p)
                                      :expand (list (list w3t-p x) (list f x))))
                   :rule-classes nil)
             (list 'defthm (sym+ f "-IS-W3T")
                   (list 'implies (list 'and (list 'consp x) (list 'equal (list famfn (list 'car x)) k))
                         (list 'equal (list w3t-p x) (list f x)))
                   :hints (list (list "Goal"
                                      :use (list (list :instance tag-thm (list kk (list 'car x))) on-tags)
                                      :in-theory (list 'disable w3t-p f famfn)))))
       (family-thms (cdr families) (1+ k) famfn w3t-p x)))))

;   - the last family is FTY's default case: its branch has no FAMFN = k
;     hypothesis, only that the tag is none of the other families' (by
;     FAMFN) nor of the clique's own kinds (REC-TAGS). Its lemma has those
;     hypotheses: on its TAGS as above; on any other tag both recognizers
;     are false (FAMFN opened shows the tag is no tag at all).
(defun not-each (terms) (if (endp terms) nil (cons (list 'not (car terms)) (not-each (cdr terms)))))

(defun famfn-is (famfn v n)
  ;; (equal (famfn v) 1) ... (equal (famfn v) n)
  (if (zp n) nil (append (famfn-is famfn v (1- n)) (list (list 'equal (list famfn v) n)))))

(defun last-branch-hyps (famfn kk n rec-tags)
  ;; the last branch's hypotheses on tag KK: not families 1..n-1, not REC-TAGS
  (append (not-each (famfn-is famfn kk (1- n))) (not-each (equal-one-of kk rec-tags))))

(defun last-family-thms (f tags n famfn w3t-p rec-tags all-tags x)
  (let* ((kk (intern-in-package-of-symbol "K" famfn))
         (on-tags (sym+ f "-IS-W3T-ON-TAGS"))
         (no-tag (sym+ f "-NO-TAG")) (w3t-none (sym+ f "-W3T-NONE")) (f-none (sym+ f "-NONE"))
         (other (last-branch-hyps famfn kk n rec-tags)))
    (list
     (list 'defthm on-tags
           (list 'implies (list 'and (list 'consp x) (cons 'or (equal-one-of (list 'car x) tags)))
                 (list 'equal (list w3t-p x) (list f x)))
           :hints (list (list "Goal" :in-theory (list 'disable f w3t-p)
                              :expand (list (list w3t-p x) (list f x))))
           :rule-classes nil)
     (list 'defthm no-tag
           (list 'implies (cons 'and (append other (not-each (equal-one-of kk tags))))
                 (list 'not (cons 'or (equal-one-of kk all-tags))))
           :hints (list (list "Goal" :in-theory (list 'enable famfn)))
           :rule-classes nil)
     (list 'defthm w3t-none
           (list 'implies (list 'not (cons 'or (equal-one-of (list 'car x) all-tags)))
                 (list 'not (list w3t-p x)))
           :hints (list (list "Goal" :in-theory (list 'disable w3t-p) :expand (list (list w3t-p x))))
           :rule-classes nil)
     (list 'defthm f-none
           (list 'implies (list 'not (cons 'or (equal-one-of (list 'car x) tags)))
                 (list 'not (list f x)))
           :hints (list (list "Goal" :in-theory (list 'disable f) :expand (list (list f x))))
           :rule-classes nil)
     (list 'defthm (sym+ f "-IS-W3T")
           (list 'implies (cons 'and (cons (list 'consp x) (subst-syms (list (cons kk (list 'car x))) other)))
                 (list 'equal (list w3t-p x) (list f x)))
           :hints (list (list "Goal"
                              :use (list on-tags (list :instance no-tag (list kk (list 'car x))) w3t-none f-none)
                              :in-theory (list 'disable w3t-p f famfn)))))))

(defun all-family-tags (families)
  (if (endp families) nil (append (second (car families)) (all-family-tags (cdr families)))))

(defun w3t-clique-equal-fn (flag types lists families famfn rec-tags state)
  (let* ((fns (w3t-fns (w state)))
         (x (intern-in-package-of-symbol "X" flag))
         (w3t-lists (all-w3t-lists lists fns))
         (all (append (strip-cars types) (strip-cadrs types) (strip-cars lists) w3t-lists))
         (hints (if families
                    (list (list "Goal"
                                :in-theory (list* 'disable famfn (append (strip-cars families) all))
                                :expand (calls-on (append (strip-cars types) (strip-cars lists) w3t-lists) x))
                          (list 'and 'stable-under-simplificationp
                                (list 'quote (list :expand (calls-on (strip-cadrs types) x)))))
                  (list (list "Goal" :in-theory (cons 'disable all)
                              :expand (calls-on all x))))))
    (value
     (list* 'progn
            (append (and families
                         (family-thms (butlast families 1) 1 famfn (second (car types)) x))
                    (and families
                         (let ((last (car (last families))))
                           (last-family-thms (first last) (second last) (len families) famfn
                                             (second (car types)) rec-tags
                                             (append rec-tags (all-family-tags families)) x)))
                    (list (list 'flag::make-flag flag (first (car types)))
                          (append (list (sym+ (intern-in-package-of-symbol "DEFTHM-" flag) (symbol-name flag)))
                                  (clique-type-thms types x)
                                  (clique-list-thms lists fns x)
                                  (list :hints hints))))))))

(defmacro w3t-clique-equal (flag types lists &optional families famfn rec-tags)
  (list 'make-event (list 'w3t-clique-equal-fn (list 'quote flag) (list 'quote types)
                          (list 'quote lists) (list 'quote families) (list 'quote famfn)
                          (list 'quote rec-tags) 'state)))
