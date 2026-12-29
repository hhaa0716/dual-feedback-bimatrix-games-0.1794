import Stitch.IntAxes
import Stitch.Polar

/-!
# The integer blossom and its exact real mean

Separate the two nested loops from their arithmetic. If the guards succeed,
each ordered triple contributes both choices of the b coordinate. The integer
sum is converted to a real mean only after all twelve terms have been added.
-/
namespace Stitch.IntCert
open Stitch.Cover (Box)

private abbrev Triple := ℕ × ℕ × ℕ

private def zeroP : Param := ⟨0, 0, 0, 0, 0⟩

private def addP (p t : Param) : Param :=
  ⟨p.a+t.a, p.m+t.m, p.c+t.c, p.am+t.am, p.ac+t.ac⟩

private def intA (B : Box) (i x : ℕ) : ℤ := if x < i then B.a1 else B.a0
private def intB (B : Box) (j x : ℕ) : ℤ := if x < j then B.b1 else B.b0

private def intM (d : Clip) (y s : ℤ) : ℤ :=
  P - (match d with
    | .affine => raw y s
    | .low => 160*(P/1000)
    | .high => 405*(P/1000))

private def intV (z : ℤ) : ℤ := min (z*(P/Q)+P/20) (13*P/10)

private def intTerm (B : Box) (k : Control) (t : Triple) (o : ℕ) : Param :=
  let a := intA B k.i t.1 * (P/Q)
  let m := intM k.clip (intA B k.i t.2.1) (intB B k.j o)
  let c := mulP m (mulP (intV (intA B k.i t.2.2)) (base (intB B k.j (1-o))))
  ⟨a, m, c, mulP a m, mulP a c⟩

private def pairStep (f : Triple → ℕ → Param) (t : Triple) (r : Param) :
    Option (ForInStep Param) :=
  match t with
  | (x,y,z) => do
    let mut p := r
    for o in [0,1] do
      let q := f (x,y,z) o
      guard (0 < q.m && q.m < P && 0 ≤ q.c && q.c ≤ q.m)
      p := addP p q
    return .yield p

private theorem blossom_eq (B : Box) (k : Control) :
    blossom B k = forIn perms zeroP (pairStep (intTerm B k)) := by
  unfold blossom
  simp only [bind_pure]
  rfl

private theorem pairStep_eq (f : Triple → ℕ → Param) (t : Triple) (r : Param)
    {q : ForInStep Param} (h : pairStep f t r = some q) :
    q = .yield (addP (addP r (f t 0)) (f t 1)) := by
  rcases t with ⟨x,y,z⟩
  simp only [pairStep, List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  rfl

private def update (f : Triple → ℕ → Param) (r : Param) (t : Triple) :=
  addP (addP r (f t 0)) (f t 1)

private theorem fold_eq (f : Triple → ℕ → Param) (ts : List Triple) (r : Param)
    {q : Param} (h : forIn ts r (pairStep f) = some q) :
    q = ts.foldl (update f) r := by
  induction ts generalizing r with
  | nil => exact (Option.some.inj h).symm
  | cons t ts ih =>
    rw [List.forIn_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hv⟩ := h
    rw [pairStep_eq f t r hu] at hv
    exact ih _ hv

private def entry (f : Triple → ℕ → Param) (k : Fin 12) :=
  f (Polar.perm k) (Polar.side k)

/-- Each field is the sum over the same ordered twelve indices as `Polar.term`. -/
private theorem fold_val (f : Triple → ℕ → Param) (v : Param → ℤ)
    (hz : v zeroP = 0) (ha : ∀ p q, v (addP p q) = v p + v q) :
    v (perms.foldl (update f) zeroP) = ∑ k : Fin 12, v (entry f k) := by
  simp only [perms, List.foldl_cons, List.foldl_nil, update, ha, hz, zero_add, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, add_assoc]
  rfl

noncomputable section

private def asTerm (q : Param) : Static.Param := ⟨ofP q.m, ofP q.c, ofP q.am, ofP q.ac⟩

private theorem fold_real (f : Triple → ℕ → Param) (v : Param → ℤ)
    (hz : v zeroP = 0) (ha : ∀ p q, v (addP p q) = v p + v q) :
    (v (perms.foldl (update f) zeroP) : ℝ) / (12 * (P:ℝ)) =
      (∑ k : Fin 12, ofP (v (entry f k)))/12 := by
  simp only [fold_val f v hz ha, Int.cast_sum, ofP, ← Finset.sum_div]
  ring

private theorem fold_params (f : Triple → ℕ → Param) :
    (perms.foldl (update f) zeroP).toReal = Static.mean12 (fun k => asTerm (entry f k)) := by
  unfold Param.toReal Static.mean12 asTerm
  congr 1
  · exact fold_real f Param.m rfl (fun _ _ => rfl)
  · exact fold_real f Param.c rfl (fun _ _ => rfl)
  · exact fold_real f Param.am rfl (fun _ _ => rfl)
  · exact fold_real f Param.ac rfl (fun _ _ => rfl)

private theorem intA_eq (B : Box) (i : Fin 4) (x : ℕ) :
    endpoint (intA B i x) = Polar.A B i x := by
  unfold intA Polar.A
  split <;> exact endpoint_nat _

private theorem intB_eq (B : Box) (j : Fin 3) (o : ℕ) :
    endpoint (intB B j o) = Polar.b B j o := by
  unfold intB Polar.b
  split <;> exact endpoint_nat _

private theorem scaled_eq (n : ℤ) : ofP (n * (P/Q)) = endpoint n := by
  norm_num [ofP, P, Q, endpoint]
  ring

private theorem intM_eq (e : Axes.Branch) (y s : ℤ) :
    ofP (intM (clipOf e) y s) = Axes.mass e (endpoint y) (endpoint s) := by
  have hs (w : ℤ) : ofP (P-w) = 1-ofP w := by
    norm_num [ofP, P, sub_div]
  cases e
  · simp only [intM, clipOf, hs, raw_real, Axes.mass, Axes.branchGamma]
  · norm_num [intM, clipOf, ofP, P, Axes.mass, Axes.branchGamma]
  · norm_num [intM, clipOf, ofP, P, Axes.mass, Axes.branchGamma]

private theorem intV_eq {z : ℤ} (hz : 218/1000 ≤ endpoint z) :
    ofP (intV z) = Freeze.factor (endpoint z) := by
  rw [Axes.factor_eq hz, intV, ofP, Int.cast_min,
    ← min_div_div_right (show (0 : ℝ) ≤ P by norm_num [P]), Int.cast_add, add_div]
  change min (ofP (z * (P/Q)) + _) _ = _
  rw [scaled_eq]
  norm_num [P]

private theorem A_bounds {B : Box} (hB : Cover.Leaf B) (i : Fin 4) (x : ℕ) :
    Cover.Outer (Polar.A B i x) := by
  have h := hB.knots
  unfold Polar.A
  split
  · exact ⟨h.loA.trans h.ordA, h.hiA⟩
  · exact ⟨h.loA, h.ordA.trans h.hiA⟩

private theorem b_bounds {B : Box} (hB : Cover.Leaf B) (j : Fin 3) (o : ℕ) :
    Cover.Outer (Polar.b B j o) := by
  have h := hB.knots
  unfold Polar.b
  split
  · exact ⟨h.loB.trans h.ordB, h.hiB⟩
  · exact ⟨h.loB, h.ordB.trans h.hiB⟩

private theorem entry_first (B : Box) (e : Axes.Branch) (i : Fin 4) (j : Fin 3) (k : Fin 12) :
    ofP (entry (intTerm B ⟨clipOf e, i, j⟩) k).a = Polar.first B i k := by
  simp only [entry, intTerm, scaled_eq, intA_eq, Polar.first]

/-- Propagate the floor errors at the base lookup and four products. The
coordinates used in the mass and the factor can be different endpoints. -/
private theorem entry_approx {B : Box} (hB : Cover.Leaf B) (e : Axes.Branch)
    (i : Fin 4) (j : Fin 3) (k : Fin 12) :
    Static.Approx (Polar.term B e i j k) (asTerm (entry (intTerm B ⟨clipOf e,i,j⟩) k)) := by
  let a := intA B i (Polar.perm k).1 * (P/Q)
  let m := intM (clipOf e) (intA B i (Polar.perm k).2.1) (intB B j (Polar.side k))
  let v := intV (intA B i (Polar.perm k).2.2)
  let b := intB B j (1 - Polar.side k)
  let c := mulP m (mulP v (base b))
  have ha : ofP a = Polar.first B i k := entry_first B e i j k
  have hm : ofP m = Axes.mass e (Polar.A B i (Polar.perm k).2.1) (Polar.b B j (Polar.side k)) := by
    rw [← intA_eq, ← intB_eq]
    exact intM_eq _ _ _
  have hv : ofP v = Freeze.factor (Polar.A B i (Polar.perm k).2.2) := by
    rw [← intA_eq]
    exact intV_eq (by rw [intA_eq]; exact (A_bounds hB _ _).1)
  have hb : endpoint b = Polar.b B j (1 - Polar.side k) := intB_eq _ _ _
  have ha' : 0 ≤ ofP a ∧ ofP a ≤ 46/10 := by
    rw [ha, Polar.first]
    have hx := A_bounds hB i (Polar.perm k).1
    exact ⟨le_trans (by norm_num) hx.1, hx.2⟩
  have hm' : Static.I (ofP m) := by
    rw [hm]
    exact Axes.mass_unit e (A_bounds hB i _).1 (A_bounds hB i _).2 (b_bounds hB j _).1
  have hv' : 0 ≤ ofP v ∧ ofP v ≤ 13/10 := by
    have hx := (A_bounds hB i (Polar.perm k).2.2).1
    rw [hv, Axes.factor_eq hx]
    exact ⟨le_min (by linarith only [hx]) (by norm_num), min_le_right _ _⟩
  have hb' : endpoint b ≤ 46/10 := by
    rw [hb]
    exact (b_bounds hB j _).2
  have hh := Static.blossom_rounding ha' hv' hm' (base_rounded hb')
    (mulP_rounded v (base b)) (mulP_rounded m (mulP v (base b)))
    (mulP_rounded a m) (mulP_rounded a c)
  unfold Polar.term
  rw [← ha, ← hm, ← hv, ← hb]
  exact hh

/-- Every successful integer blossom has the exact A-coordinate and approximates
the four other coefficients with the errors used by the support certificate. -/
theorem blossom_real {B : Box} (hB : Cover.Leaf B) (e : Axes.Branch) (i : Fin 4)
    (j : Fin 3) {p : Param} (hb : blossom B ⟨clipOf e, i.val, j.val⟩ = some p) :
    p.A = Polar.meanA B i ∧ Static.Approx (Polar.meanP B e i j) p.toReal := by
  rw [blossom_eq] at hb
  rw [fold_eq _ _ _ hb]
  constructor
  · unfold Param.A Polar.meanA
    rw [fold_real _ Param.a rfl (fun _ _ => rfl)]
    exact congrArg (fun x : ℝ => x / 12) (Finset.sum_congr rfl fun k _ => entry_first B e i j k)
  · rw [fold_params]
    exact Static.mean12_approx (entry_approx hB e i j)

#print axioms blossom_real

end
end Stitch.IntCert