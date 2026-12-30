import Tape.Words

/-!
# Binary naturals on a polynomial-time tape

A natural is a canonical little-endian bit list. Prefixing a bit must suppress
the leading zero in the special case of zero. Iterators below bound the
encoded sizes of their accumulators.
-/

namespace Stitch.Tape

variable {X : Type} {E f : X → W} {b : X → Bool} {n i m : X → ℕ}

/-- Decode a little-endian binary numeral, permitting redundant high zeros. -/
def ofBits (l : W) : ℕ := l.foldr Nat.bit 0

@[simp] theorem ofBits_bits (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rw [Nat.zero_bits]; rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    exact congrArg (Nat.bit b) ih

theorem size_ofBits_le (w : W) : (ofBits w).size ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons b l ih =>
    change (Nat.bit b (ofBits l)).size ≤ l.length + 1
    by_cases hz : Nat.bit b (ofBits l) = 0
    · simp [hz]
    · rw [Nat.size_bit hz]
      exact Nat.succ_le_succ ih

theorem shiftRight_bits (x j : ℕ) : (x >>> j).bits = x.bits.drop j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.shiftRight_succ, ← Nat.div2_val, Nat.div2_bits_eq_tail, ih, List.tail_drop]

theorem bits_nil_iff (x : ℕ) : x.bits = [] ↔ x = 0 := by
  rw [← List.length_eq_zero_iff, Nat.size_eq_bits_len, Nat.size_eq_zero]

private theorem prepend_bit (a : Bool) (x : ℕ) :
    (if x.bits = [] ∧ ¬ a = true then [] else a :: x.bits) = (Nat.bit a x).bits := by
  simp only [bits_nil_iff]
  split
  · rename_i h
    obtain ⟨rfl, h⟩ := h
    have e : a = false := by cases a <;> simp_all
    subst a
    exact Nat.zero_bits.symm
  · rename_i h
    exact (Nat.bits_append_bit x a (fun hx => by by_contra ha; exact h ⟨hx, ha⟩)).symm

private theorem append_prefix (l : W) {i : ℕ} (hi : i < l.length) :
    Nat.bit ((l.drop i).head?.getD false) (ofBits (l.take i).reverse) =
      ofBits (l.take (i+1)).reverse := by
  rw [List.head?_drop, List.getElem?_eq_getElem hi, List.take_succ_eq_append_getElem hi,
    List.reverse_append]
  rfl

private theorem head_bodd (x : ℕ) : x.bits.head?.getD false = x.bodd := by
  rw [Nat.bodd_eq_bits_head]
  cases x.bits <;> rfl

theorem B.bit (h : BP E b) (hn : B E n) : B E (fun x => Nat.bit (b x) (n x)) := by
  have hz := D.and (P.empty hn) (D.not h.eq_true)
  exact P.congr (D.ite hz (P.const []) (BP.cons h hn)) (fun x => prepend_bit (b x) (n x))

theorem B.bodd (h : B E n) : BP E (fun x => (n x).bodd) :=
  BP.congr (P.head h) (fun _ => head_bodd _)

theorem B.div2 (h : B E n) : B E (fun x => (n x).div2) :=
  P.congr (P.tail h) (fun _ => (Nat.div2_bits_eq_tail _).symm)

theorem B.size (h : B E n) : U E (fun x => (n x).size) :=
  U.congr (P.wordLen h) (fun _ => Nat.size_eq_bits_len _)

theorem B.shiftRight (h : B E n) (hi : U E i) : B E (fun x => n x >>> i x) :=
  P.congr (P.drop h hi) (fun _ => (shiftRight_bits _ _).symm)

/-- Iterate a binary register whose bit length stays within a polynomial bound.
The step receives the original input, the unary index and the current register. -/
theorem B.iter {s : X → ℕ → ℕ} (hn : U E n) (init : B E (fun x => s x 0))
    (hm : Small E m) (bound : ∀ x i, i ≤ n x → (s x i).size ≤ m x)
    (step : ∀ {F : Step n → W}, P F (fun y => E y.1) → U F (fun y => y.2.val) →
      B F (fun y => s y.1 y.2.val) → B F (fun y => s y.1 (y.2.val+1))) :
    B E (fun x => s x (n x)) := by
  let w := fun x i => (s x i).bits
  refine P.iter (s := w) hn init ?_ ?_
  · obtain ⟨q, hq⟩ := hm
    refine ⟨q, fun x i hi => ?_⟩
    exact (Nat.size_eq_bits_len _).le.trans ((bound x i hi).trans (hq x))
  · exact step (P.env E n w) (U.idx E n w) (P.prev E n w)


/-- The two-register variant uses one self-delimiting pair as its state. -/
theorem B.iter₂ {s t : X → ℕ → ℕ} (hn : U E n) (init : B E (fun x => s x 0))
    (init' : B E (fun x => t x 0)) (hm : Small E m)
    (bound : ∀ x i, i ≤ n x → (s x i).size ≤ m x ∧ (t x i).size ≤ m x)
    (step : ∀ {F : Step n → W}, P F (fun y => E y.1) → U F (fun y => y.2.val) →
      B F (fun y => s y.1 y.2.val) → B F (fun y => t y.1 y.2.val) →
      B F (fun y => s y.1 (y.2.val+1)) ∧ B F (fun y => t y.1 (y.2.val+1))) :
    B E (fun x => s x (n x)) ∧ B E (fun x => t x (n x)) := by
  let w := fun x i => pair (s x i).bits (t x i).bits
  have run : P E (fun x => w x (n x)) := by
    refine P.iter (s := w) hn (P.fork init init') ?_ ?_
    · obtain ⟨q, hq⟩ := (((Small.const 2).mul hm).add (Small.const 1)).add hm
      refine ⟨q, fun x i hi => ?_⟩
      obtain ⟨hs, ht⟩ := bound x i hi
      simp only [w, pair_length, Nat.size_eq_bits_len]
      exact le_trans (by dsimp; omega) (hq x)
    · have prev := P.prev E n w
      obtain ⟨u, v⟩ := step (P.env E n w) (U.idx E n w) prev.fst prev.snd
      exact P.fork u v
  exact ⟨run.fst, run.snd⟩

/-- Normalize a numeral by reading its bits from most to least significant.
The accumulator has at most one bit per input bit. -/
theorem B.ofBits (h : P E f) : B E (fun x => Stitch.Tape.ofBits (f x)) := by
  let n := fun x => (f x).reverse.length
  let s := fun x i => Stitch.Tape.ofBits ((f x).reverse.take i).reverse
  have r := h.rev
  have run : B E (fun x => s x (n x)) := by
    refine B.iter (s := s) r.len (B.const 0) r.length ?_ ?_
    · intro x i _
      exact (size_ofBits_le _).trans (by simp)
    · intro F env idx acc
      have source := env.comp (r.along (fun y : Step n => y.1))
      exact B.congr (B.bit (source.drop idx).head acc)
        (fun y => append_prefix (f y.1).reverse y.2.isLt)
  exact run.congr (fun x => by simp only [s, n, List.take_length, List.reverse_reverse])

end Stitch.Tape
