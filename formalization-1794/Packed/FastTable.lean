import Packed.FastGroup

/-! Reuse each slope table on boxes which only differ in the z axis.
The elaborators only construct ordinary natural-number literals. The
proposal for the parameter table is rechecked by kernel reduction
against the original make function. -/

deriving instance DecidableEq for Stitch.IntCert.Param

namespace Stitch.Packed.Fast
open Lean Elab Term Meta
elab "wideSix% " s:str : term => do
  let mut num := 0
  let mut bits := 0
  let mut fields := #[]
  let mut ms := #[]
  for c in s.getString.toList do
    let v := c.toNat
    if v == 126 then
      fields := fields.push (mkRawNatLit (num <<< bits))
      bits := 0
      num := 0
      if fields.size == 6 then
        ms := ms.push (mkAppN (mkConst `Stitch.Packed.Fast.Six.mk) fields)
        fields := #[]
    else if v == 125 then bits := bits + 128
    else if v >= 65536 then
      num := (num <<< (bits + 98)) + (v - 65536)
      bits := 0
    else num := (num <<< 15) + (v - 12288)
  if !fields.isEmpty then throwError "incomplete packed control"
  mkListLit (mkConst `Stitch.Packed.Fast.Six) ms.toList
end Stitch.Packed.Fast

namespace Stitch.Packed.Fast
open IntCert

def axes (a b c d : Nat) : Cover.Box := ⟨a,b,c,d,0,0⟩
def make (u : Cover.Box) : List (Option Param) :=
  (controls u).map fun k =>
    match quickBlossom u k with
    | none => none
    | some p => if param p then some p else none

def specialized (u : Cover.Box) (g : Group) (m : List Six) (ps : List (Option Param)) : Bool :=
  let j := quickCoeffs g true
  let d := quickCoeffs g false
  (g.sum == 100000000) && constraints (rows u) && nn j && nn d &&
    ps.zipIdx.all fun (v,r) =>
      match v with
      | none => false
      | some p =>
        let l := m[r]?.getD default
        l.valid && initial p u.z1 (g.dsum) + line p (rows u) j d l < threshold

open Lean Elab Term Meta

elab "fastParams% " a:num b:num c:num d:num : term => do
  let out := make (axes a.getNat b.getNat c.getNat d.getNat)
  let mut ms := #[]
  let int (n : Int) := mkApp (mkConst `Int.ofNat) (mkRawNatLit n.toNat)
  for y in out do
    match y with
    | none => throwError "invalid parameters"
    | some p =>
      let v := mkApp5 (mkConst `Stitch.IntCert.Param.mk)
        (int p.a) (int p.m) (int p.c) (int p.am) (int p.ac)
      ms := ms.push (mkApp2 (mkConst `Option.some [.zero]) (mkConst `Stitch.IntCert.Param) v)
  mkListLit (mkApp (mkConst `Option [.zero]) (mkConst `Stitch.IntCert.Param)) ms.toList

end Stitch.Packed.Fast

namespace Stitch.Packed.Fast
open IntCert

theorem use_params (u : Cover.Box) (g : Group) (m : List Six) (ps : List (Option Param))
    (he : make (axes u.a0 u.a1 u.b0 u.b1) = ps) (h : specialized u g m ps = true) :
    Checked u := by
  have he' : make u = ps := he
  rw [← he'] at h
  simp only [specialized, make, ← List.map_zipIdx, List.all_map, Bool.and_eq_true] at h
  apply checked u g m
  simp only [quick, Bool.and_eq_true]
  refine ⟨h.1, List.all_eq_true.mpr ?_⟩
  rintro ⟨k,r⟩ hr
  have ht := List.all_eq_true.mp h.2 (k,r) hr
  dsimp only [Function.comp_apply, Prod.map, id_eq] at ht ⊢
  cases hb : quickBlossom u k with
  | none => simp [hb] at ht
  | some p =>
    by_cases hp : param p = true
    · simpa only [hb, hp, ↓reduceIte, Bool.and_true] using ht
    · simp [hb, hp] at ht
#print axioms use_params
end Stitch.Packed.Fast
