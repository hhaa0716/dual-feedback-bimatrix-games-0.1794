import Uniform.Input
import Uniform.CircuitCost

/-! Dispatch by the two header fields. All equalities below concern the original
bit-string interpreter, including its program parser and its charge function. -/
namespace Stitch.Uniform
open Fixed

variable {m n l : ℕ}

theorem dispatch (g : Bit.GamePair (Fin m) (Fin n)) (h : (canonical g).length ≤ l)
    (u : ℕ → ℕ → List Bool) (c : Circuit m n) (hu : u m n = c.serialize) :
    Bundle.execute (Bundle.bundle l u) (canonical g) = c.execute (canonical g) ∧
    Bundle.charge (Bundle.bundle l u) (canonical g) =
      (Bundle.bundle l u).length + (Bit.decode (canonical g)).charge +
        (c.size + c.charge (canonical g)) := by
  have hd := (canonical_dims g).trans h
  have hrow := (canonical_shape g).1
  have hcol := (canonical_shape g).2.1
  have hp : Bundle.program (Bundle.bundle l u) (canonical g) = c.serialize := by
    simp only [Bundle.program, hrow, hcol]
    exact (Bundle.select_bundle (by omega) (by omega) u).trans hu
  simp only [Bundle.execute, Bundle.charge, hp, Circuit.interpret, Circuit.meter, hrow, hcol]
  constructor
  · change (Circuit.restore m n c.serialize).execute (canonical g) = _
    rw [Circuit.restore_serialize]
  · change _ + (c.serialize.length + (Circuit.restore m n c.serialize).charge (canonical g)) = _
    rw [Circuit.restore_serialize,Circuit.serialize_length]

theorem scan_bound (g : Bit.GamePair (Fin m) (Fin n)) (h : (canonical g).length ≤ l) :
    (Bit.decode (canonical g)).charge ≤ Bit.decodeP.eval l := by
  apply (canonical_charge g).trans
  simp only [Bit.decodeP, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  gcongr

/-- A simultaneous bound for all games and all circuits with the given
depth and size bound. Only the generated circuit is used in this estimate. -/
theorem run_bound (d : ℕ) (S : Polynomial ℕ) :
    ∃ P : Polynomial ℕ, ∀ {m n l : ℕ} (g : Bit.GamePair (Fin m) (Fin n)) (c : Circuit m n),
      (canonical g).length ≤ l → c.size ≤ S.eval l →
      (∀ i, Shallow d (c.left i)) → (∀ j, Shallow d (c.right j)) →
      (Bit.decode (canonical g)).charge + (c.size + c.charge (canonical g)) ≤ P.eval l := by
  obtain ⟨R,hR⟩ := circuit_cost d
  let T := Polynomial.X + S + Bit.decodeP
  refine ⟨Bit.decodeP + (S + R.comp T), ?_⟩
  intro m n l g c hl hs hu hv
  have he : T.eval l = l + S.eval l + Bit.decodeP.eval l := by
    simp only [T, Polynomial.eval_add, Polynomial.eval_X]
  have hc := scan_bound g hl
  have hd := (canonical_dims g).trans hl
  rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_comp]
  refine Nat.add_le_add hc (Nat.add_le_add hs (hR c _ _ (by omega) (by omega) hu hv
    (by omega) ?_))
  exact fun k => (canonical_fits g k).up (by omega)

end Stitch.Uniform
