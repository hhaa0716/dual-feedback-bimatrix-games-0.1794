import Packed.FastTest
import Packed.FastLiteral

/-! The same checker with 44 natural mass fields. Group.array
converts the fields to the original signed array. The three closing
identities allow direct evaluation without repeated array lookups. -/

namespace Stitch.Packed.Fast
open IntCert
structure Group where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat
  v8 : Nat
  v9 : Nat
  v10 : Nat
  v11 : Nat
  v12 : Nat
  v13 : Nat
  v14 : Nat
  v15 : Nat
  v16 : Nat
  v17 : Nat
  v18 : Nat
  v19 : Nat
  v20 : Nat
  v21 : Nat
  v22 : Nat
  v23 : Nat
  v24 : Nat
  v25 : Nat
  v26 : Nat
  v27 : Nat
  v28 : Nat
  v29 : Nat
  v30 : Nat
  v31 : Nat
  v32 : Nat
  v33 : Nat
  v34 : Nat
  v35 : Nat
  v36 : Nat
  v37 : Nat
  v38 : Nat
  v39 : Nat
  v40 : Nat
  v41 : Nat
  v42 : Nat
  v43 : Nat

def Group.array (m : Group) : Array Int := #[(m.v0 : Int), (m.v1 : Int), (m.v2 : Int), (m.v3 : Int), (m.v4 : Int), (m.v5 : Int), (m.v6 : Int), (m.v7 : Int), (m.v8 : Int), (m.v9 : Int), (m.v10 : Int), (m.v11 : Int), (m.v12 : Int), (m.v13 : Int), (m.v14 : Int), (m.v15 : Int), (m.v16 : Int), (m.v17 : Int), (m.v18 : Int), (m.v19 : Int), (m.v20 : Int), (m.v21 : Int), (m.v22 : Int), (m.v23 : Int), (m.v24 : Int), (m.v25 : Int), (m.v26 : Int), (m.v27 : Int), (m.v28 : Int), (m.v29 : Int), (m.v30 : Int), (m.v31 : Int), (m.v32 : Int), (m.v33 : Int), (m.v34 : Int), (m.v35 : Int), (m.v36 : Int), (m.v37 : Int), (m.v38 : Int), (m.v39 : Int), (m.v40 : Int), (m.v41 : Int), (m.v42 : Int), (m.v43 : Int)]
def Group.dsum (m : Group) : Nat := m.v22 + m.v23 + m.v24 + m.v25 + m.v26 + m.v27 + m.v28 + m.v29 + m.v30 + m.v31 + m.v32 + m.v33 + m.v34 + m.v35 + m.v36 + m.v37 + m.v38 + m.v39 + m.v40 + m.v41 + m.v42 + m.v43
def Group.sum (m : Group) : Nat := m.v0 + m.v1 + m.v2 + m.v3 + m.v4 + m.v5 + m.v6 + m.v7 + m.v8 + m.v9 + m.v10 + m.v11 + m.v12 + m.v13 + m.v14 + m.v15 + m.v16 + m.v17 + m.v18 + m.v19 + m.v20 + m.v21 + m.v22 + m.v23 + m.v24 + m.v25 + m.v26 + m.v27 + m.v28 + m.v29 + m.v30 + m.v31 + m.v32 + m.v33 + m.v34 + m.v35 + m.v36 + m.v37 + m.v38 + m.v39 + m.v40 + m.v41 + m.v42 + m.v43
end Stitch.Packed.Fast

namespace Stitch.Packed.Fast
open IntCert

private def numbers (m : Group) : List Nat :=
  [m.v0, m.v1, m.v2, m.v3, m.v4, m.v5, m.v6, m.v7, m.v8, m.v9, m.v10, m.v11, m.v12, m.v13, m.v14, m.v15, m.v16, m.v17, m.v18, m.v19, m.v20, m.v21, m.v22, m.v23, m.v24, m.v25, m.v26, m.v27, m.v28, m.v29, m.v30, m.v31, m.v32, m.v33, m.v34, m.v35, m.v36, m.v37, m.v38, m.v39, m.v40, m.v41, m.v42, m.v43]

private theorem values (m : Group) :
    m.array.toList = (numbers m).map (fun n : Nat => (n:Int)) := by rfl

private theorem cast_values (m : Group) : m.array.toList.sum = (m.sum : Int) := by
  rw [values]
  simp only [numbers, Group.sum, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Int.add_zero, Int.natCast_add, ← Int.add_assoc]

theorem valid_group (m : Group) (h : m.sum = 100000000) :
    validMass m.array = true := by
  simp only [validMass, Bool.and_eq_true, beq_iff_eq, ← Array.all_toList,
    List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · intro x hx
    rw [values] at hx
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
    exact Int.natCast_nonneg n
  · rw [cast_values, h]
    rfl

theorem dMass_group (m : Group) : dMass m.array = (m.dsum : Int) := by
  rw [dMass, values]
  simp only [numbers, Group.dsum, List.map_cons, List.map_nil, List.drop_succ_cons,
    List.drop_zero, List.sum_cons, List.sum_nil, Int.add_zero, Int.natCast_add, ← Int.add_assoc]

#print axioms valid_group
#print axioms dMass_group
end Stitch.Packed.Fast

namespace Stitch.Packed.Fast
open IntCert

def v0 (m : Group) (i : Slot) : Int :=
  match i.val with
  | 0 => m.v0
  | 1 => m.v1
  | 2 => m.v2
  | 3 => m.v3
  | 4 => m.v4
  | 5 => m.v5
  | 6 => m.v6
  | 7 => m.v7
  | 8 => m.v8
  | 9 => m.v9
  | _ => m.v10

def v11 (m : Group) (i : Slot) : Int :=
  match i.val with
  | 0 => m.v11
  | 1 => m.v12
  | 2 => m.v13
  | 3 => m.v14
  | 4 => m.v15
  | 5 => m.v16
  | 6 => m.v17
  | 7 => m.v18
  | 8 => m.v19
  | 9 => m.v20
  | _ => m.v21

def v22 (m : Group) (i : Slot) : Int :=
  match i.val with
  | 0 => m.v22
  | 1 => m.v23
  | 2 => m.v24
  | 3 => m.v25
  | 4 => m.v26
  | 5 => m.v27
  | 6 => m.v28
  | 7 => m.v29
  | 8 => m.v30
  | 9 => m.v31
  | _ => m.v32

def v33 (m : Group) (i : Slot) : Int :=
  match i.val with
  | 0 => m.v33
  | 1 => m.v34
  | 2 => m.v35
  | 3 => m.v36
  | 4 => m.v37
  | 5 => m.v38
  | 6 => m.v39
  | 7 => m.v40
  | 8 => m.v41
  | 9 => m.v42
  | _ => m.v43

def quickCoeffs (m : Group) (isJ : Bool) : Cost :=
  let l := if isJ then v0 m else v22 m
  let r := if isJ then v11 m else v33 m
  ⟨fastwL l + fastwR r, fastSL l + fastSR r, fastUL l + fastUR r,
   if isJ then fastJ else 0, if isJ then fastF else 0⟩

def quick (u : Cover.Box) (g : Group) (m : List Six) : Bool :=
  let j := quickCoeffs g true
  let d := quickCoeffs g false
  (g.sum == 100000000) && constraints (rows u) && nn j && nn d &&
    (controls u).zipIdx.all fun (k,r) =>
      let l := m[r]?.getD default
      match quickBlossom u k with
      | none => false
      | some p => l.valid && param p &&
        initial p u.z1 (g.dsum : Int) + line p (rows u) j d l < threshold

open Lean Elab Term Meta
elab "fastGroup% " "[" xs:num,* "]" : term => do
  let vals := xs.getElems.map fun x => mkRawNatLit x.getNat
  if vals.size != 44 then throwError "wrong number of masses"
  return mkAppN (mkConst `Stitch.Packed.Fast.Group.mk) vals

end Stitch.Packed.Fast

namespace Stitch.Packed.Fast
open IntCert

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem coeffs_eq (m : Group) (j : Bool) : quickCoeffs m j = quickCost m.array j := by
  cases j <;> rfl

theorem checked (u : Cover.Box) (g : Group) (m : List Six) (h : quick u g m = true) :
    Checked u := by
  refine ⟨g.array, m, ?_⟩
  simp only [quick, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h, hs⟩, hj⟩, hd⟩, ht⟩ := h
  simp only [test, Bool.and_eq_true, ← coeffs_eq]
  refine ⟨⟨⟨⟨valid_group g (beq_iff_eq.mp h), hs⟩, hj⟩, hd⟩, ?_⟩
  unfold testControl
  rw [dMass_group]
  exact ht

#print axioms checked
end Stitch.Packed.Fast
