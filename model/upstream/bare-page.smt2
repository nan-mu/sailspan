; Check the discarded calculation as well as the no-split result.
; Pinned types.sail: pagesize_bits=12, max_mem_width_bytes_exp=3.
; Pinned sys/split_access_utils.sail:105-114.
; Expect unsat, sat. The control shows that the discarded branch itself
; could split a symbolic execution, even though Bare ignores its result.
(set-logic QF_AUFBV)
(declare-const a (_ BitVec 32))
(declare-const n (_ BitVec 32))
(assert (or (= n #x00000001) (= n #x00000002)
            (= n #x00000004) (= n #x00000008)))
(define-fun last () (_ BitVec 32) (bvsub (bvadd a n) #x00000001))
(define-fun cross () Bool
 (distinct (bvand a #xfffff000) (bvand last #xfffff000)))
(define-fun count () (_ BitVec 32)
 (bvsub #x00000008 (bvand a #x00000007)))
(push)
(assert (and cross (not (and (bvugt count #x00000000) (bvult count n)))))
(check-sat)
(pop)
(push)
(assert (and cross (= a #x00000fff) (= n #x00000004)))
(check-sat)
(pop)
