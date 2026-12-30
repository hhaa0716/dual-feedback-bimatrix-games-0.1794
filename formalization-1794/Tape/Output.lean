import Tape.OutputFields
import Tape.Pack
import Tape.NatAdd
import Bit.Stream

/-! The strategy stream emits signed rational words with interleaved
numerator and denominator bits. Each word is framed independently, so
the last payload bit is followed by a zero continuation flag. -/

namespace Stitch.Tape
variable {X : Type} {E : X → W} {m n : X → ℕ} {q : X → ℚ}

private theorem continuation (f : W → W) (hz : f [] = [])
    (hs : ∀ b s, f (b::s) = b :: (!s.isEmpty) :: f s) (w : W) :
    f w = Fixed.Code.pack (fun i : Fin w.length =>
      [(w.drop i.val).head?.getD false, decide (i.val + 1 < w.length)]) := by
  induction w with
  | nil => exact hz
  | cons b s ih =>
    rw [hs]
    have stop : (!s.isEmpty) = decide (0 + 1 < (b::s).length) := by
      cases s <;> simp
    rw [stop, ih]
    simp only [List.length_cons, Fixed.Code.pack, Fin.val_zero, List.drop_zero,
      List.head?_cons, Option.getD_some, Fin.val_succ, List.drop_succ_cons,
      Nat.succ_lt_succ_iff]
    rfl

private theorem framed_pack (f : W → W) {r : ℕ} (a : Fin r → ℚ) :
    (List.ofFn (fun i => Bit.ratWire (a i))).flatMap f =
      Fixed.Code.pack (fun i => f (Bit.ratWire (a i))) := by
  induction r with
  | zero => simp [Fixed.Code.pack]
  | succ r ih =>
    rw [List.ofFn_succ, List.flatMap_cons, Fixed.Code.pack]
    exact congrArg (_ ++ ·) (ih (fun i => a i.succ))

private theorem program_frame (f : W → W) (hz : f [] = [])
    (hs : ∀ b s, f (b::s) = b :: (!s.isEmpty) :: f s)
    {w : X → W} (h : P E w) : P E (fun x => f (w x)) := by
  let len := fun x => (w x).length
  have g := (P.base E len).comp (h.along (fun y : Step len => y.1))
  have idx := U.index E len
  have bit := (g.drop idx).head
  have more : BP (idxEnv E len) (fun y => decide (y.2.val + 1 < len y.1)) := by
    apply BP.congr (D.toBP (U.lt (U.add idx (U.const 1)) g.len))
    intro y
    simp [truth,len]
  simp_rw [continuation f hz hs]
  exact Arr.pack (a := fun x (i : Fin (len x)) =>
    [(w x |>.drop i.val).head?.getD false, decide (i.val + 1 < len x)])
    h.len (BP.cons bit more)

private theorem field_width (h : Q E q) : U E (fun x => Bit.rationalWidth (q x)) := by
  have a := B.size (B.sub h.1.1 (B.const 1))
  have b := B.size (B.sub h.2 (B.const 1))
  apply U.congr (U.ite (U.le a b) b a)
  intro x
  exact (max_def _ _).symm

private theorem field_program (h : Q E q) : P E (fun x => Bit.ratWire (q x)) := by
  let len := fun x => Bit.rationalWidth (q x) + 1
  have size : U E len := U.add (field_width h) (U.const 1)
  have env := P.base E len
  have ha := env.comp (P.along h.1.1 (fun y : Step len => y.1))
  have hb := env.comp (P.along h.2 (fun y : Step len => y.1))
  have idx := U.index E len
  have sign : BP E (fun x => decide ((q x).num < 0)) := by
    apply BP.congr h.1.2.toBP
    intro x
    simp [truth]
  simp_rw [output_fields]
  apply BP.cons sign
  apply P.push
  exact Arr.pack (a := fun x (i : Fin (len x)) =>
    [((q x).num.natAbs.bits.drop i.val).head?.getD false,
      ((q x).den.bits.drop i.val).head?.getD false]) size
    (BP.cons (ha.drop idx).head (hb.drop idx).head)

private theorem half_program (f : W → W) (hz : f [] = [])
    (hs : ∀ b s, f (b::s) = b :: (!s.isEmpty) :: f s)
    {a : ∀ x, Fin (m x) → ℚ} (hm : U E m) (ha : QA E m a) :
    P E (fun x => (List.ofFn (fun i => Bit.ratWire (a x i))).flatMap f) := by
  simp_rw [framed_pack]
  exact Arr.pack (a := fun x i => f (Bit.ratWire (a x i))) hm
    (program_frame f hz hs (field_program ha))

theorem Q.stream {a : ∀ x, Fin (m x) → ℚ} {b : ∀ x, Fin (n x) → ℚ}
    (hm : U E m) (hn : U E n) (ha : QA E m a) (hb : QA E n b) :
    P E (fun x => Bit.ratStream (a x) (b x)) := by
  unfold Bit.ratStream
  simp_rw [List.flatMap_append]
  exact P.append (half_program _ rfl (fun _ _ => rfl) hm ha)
    (half_program _ rfl (fun _ _ => rfl) hn hb)

#print axioms Q.stream
end Stitch.Tape
