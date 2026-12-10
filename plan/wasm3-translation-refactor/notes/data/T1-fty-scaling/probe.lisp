(in-package "ACL2")
(include-book "centaur/fty/top" :dir :system)
; an existing recognizer, wrapped as a fixtype
(defun my-nat-p (x) (declare (xargs :guard t)) (natp x))
(defun my-nat-fix (x) (declare (xargs :guard t)) (if (my-nat-p x) x 0))
(defthm my-nat-fix-when-p (implies (my-nat-p x) (equal (my-nat-fix x) x)))
(defthm my-nat-p-of-fix (my-nat-p (my-nat-fix x)))
(fty::deffixtype my-nat :pred my-nat-p :fix my-nat-fix :equiv my-nat-equiv :define t)
; a parameterized recognizer for a dependent field
(defun dep-p (c nt) (declare (xargs :guard t)) (and (natp c) (if (eq nt :small) (< c 10) t)))
(fty::deftypes probe
  (fty::deftagsum pinstr
    :layout :list
    (:nop ())
    (:br ((l my-nat)))
    (:const ((nt symbolp :reqfix (if (dep-p c nt) nt :small)) (c :reqfix (if (dep-p c nt) c 5))) :require (dep-p c nt))
    (:block ((bt my-nat) (body pinstr-list))))
  (fty::deflist pinstr-list :elt-type pinstr :true-listp t))
(defconst *p* (list (pinstr-nop) (pinstr-br 3) (pinstr-const :small 5) (pinstr-block 1 (list (pinstr-nop)))))
(value-triple (cw "~x0~%" *p*))
(value-triple (pinstr-p '(:const :small 50)))
(value-triple (pinstr-p '(:br 3 4)))
(value-triple (pinstr-p '(:br 3 . 4)))
(value-triple (pinstr-p '(:nop)))
(value-triple (pinstr-p '(:nop . 1)))
:pe pinstr-p
(defthm pinstr-p-shape
  (equal (pinstr-p x)
         (or (and (consp x) (eq (car x) :nop) (true-listp (cdr x)) (equal (len (cdr x)) 0))
             (and (consp x) (eq (car x) :br) (true-listp (cdr x)) (equal (len (cdr x)) 1) (my-nat-p (cadr x)))
             (and (consp x) (eq (car x) :const) (true-listp (cdr x)) (equal (len (cdr x)) 2)
                  (symbolp (cadr x)) (dep-p (caddr x) (cadr x)))
             (and (consp x) (eq (car x) :block) (true-listp (cdr x)) (equal (len (cdr x)) 2)
                  (my-nat-p (cadr x)) (pinstr-list-p (caddr x)))))
  :hints (("Goal" :expand ((pinstr-p x)) :in-theory (enable len)))
  :rule-classes nil)
