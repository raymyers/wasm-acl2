;; deftranssum over list-layout tagsums in a recursive group: FTY refuses it
;; ("mutually recursive transsum members aren't supported: PCTL"). acl2 < probe-transsum.lisp
(in-package "ACL2")
(include-book "centaur/fty/top" :dir :system)
(fty::deftypes probe
  (fty::deftagsum pctl :layout :list
    (:nop ())
    (:block ((bt natp) (body pinstr-list))))
  (fty::deftagsum pnum :layout :list
    (:const ((nt symbolp) (c natp)))
    (:drop ()))
  (fty::deftranssum pinstr (pctl pnum))
  (fty::deflist pinstr-list :elt-type pinstr :true-listp t))
(value-triple (cw "~x0~%" (list (pctl-nop) (pnum-const :a 5) (pctl-block 1 (list (pnum-drop))))))
(value-triple (list (pinstr-p '(:nop)) (pinstr-p '(:const :a 5)) (pinstr-p '(:block 1 ((:drop))))
                    (pinstr-p '(:block 1 ((:zzz)))) (pinstr-p '(:nop 1))))
(defun f (x) (declare (xargs :guard (pinstr-p x)))
  (pinstr-case x
    :pctl (pctl-case x :nop 1 :block (pctl-block->bt x))
    :pnum 2))
(value-triple (f '(:block 7 nil)))
