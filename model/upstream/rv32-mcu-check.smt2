; Run with z3. The expected sequence is unsat, unsat, unsat, unsat, sat.
; Bitvector obligations for the guarded RV32 profile reductions.
(set-logic QF_AUFBV)
(declare-const a (_ BitVec 32))
(declare-const byte (_ BitVec 8))
(declare-const original_mask (_ BitVec 8))
(declare-const page_split Bool)
(declare-const reserved Bool)
(declare-const translated Bool)
(define-fun wide () (_ BitVec 64) ((_ zero_extend 32) a))
(define-fun top () (_ BitVec 64) #x0000000100000000)
(define-fun inside ((n (_ BitVec 64))) Bool
  (and (bvule wide top) (bvule (bvadd wide n) top) (bvule wide (bvadd wide n))))
; One byte is wholly inside the full 32-bit first PMA region, including
; the maximum address. It is naturally aligned, regardless of its address.
(push)
(assert (not (and (inside #x0000000000000001)
                  (= (bvurem a #x00000001) #x00000000))))
(check-sat)
(pop)
; Page splitting is disabled in Bare mode. Keep the reservation exclusion.
(push)
(assert (distinct (and translated page_split (not reserved))
                  (and (ite translated page_split false) (not reserved))))
(check-sat)
(pop)
; The original range check sees one address, one term and no wrap. In the
; physical loop N * split_width = 1 over positive integers, so N = 1,
; split_width = 1 and the only index is 0. A prior overlapping byte is
; still rejected. This argument does not cover a byte of a larger request.
(define-fun fragment () (_ BitVec 64) ((_ zero_extend 32) (bvadd a #x00000000)))
(define-fun delta () (_ BitVec 64) (bvsub fragment wide))
(define-fun bitmask () (_ BitVec 8) (bvshl #x01 ((_ extract 7 0) delta)))
(define-fun overlap ((m (_ BitVec 8))) Bool
  (not (= (bvand original_mask m) #x00)))
(push)
(assert (or (not (= delta #x0000000000000000))
            (bvugt (bvadd delta #x0000000000000001) #x0000000000000001)
            (distinct (overlap bitmask) (overlap #x01))
            (distinct (bvor original_mask bitmask) (bvor original_mask #x01))))
(check-sat)
(pop)
; For n = 1 only j = 0 contributes in xdp_access. An arbitrary byte
; includes the zero result on failure. The context pointer shortcuts
; require n = 4. Store staging starts from zero. Keep rejection by
; unsupported kind or an incomplete mask independent of the data identity.
(define-fun ext () (_ BitVec 64) ((_ zero_extend 56) byte))
(define-fun read_value () (_ BitVec 64)
  (bvor #x0000000000000000 (bvshl ext #x0000000000000000)))
(define-fun back () (_ BitVec 64)
  ((_ zero_extend 56) ((_ extract 7 0) (bvlshr read_value (bvmul #x0000000000000008 delta)))))
(define-fun staged_store () (_ BitVec 64)
  (bvor #x0000000000000000 (bvshl ext (bvmul #x0000000000000008 delta))))
(push)
(assert (or (distinct read_value back) (distinct staged_store ext)))
(check-sat)
(pop)
; Negative control. A word at the top of the same address space may
; cross the region, so the full PMA path must remain for wider requests.
(push)
(assert (and (= a #xffffffff) (not (inside #x0000000000000004))))
(check-sat)
(pop)
