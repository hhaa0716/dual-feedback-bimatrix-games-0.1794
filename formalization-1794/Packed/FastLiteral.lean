import Packed.FastRaw
import Lean.Elab.Term
import Lean.Meta.AppBuilder

open Lean Elab Term Meta
namespace Stitch.Packed.Fast

/-- A literal constructor for six ordinary Nat fields. No judgement here
is used as a proof. Every field becomes a kernel numeral. -/
elab "fastSix% " "[" xs:num,* "]" : term => do
  let mut ms := #[]
  let mut vals := #[]
  for x in xs.getElems do
    vals := vals.push (mkRawNatLit x.getNat)
    if vals.size == 6 then
      ms := ms.push (mkAppN (mkConst `Stitch.Packed.Fast.Six.mk) vals)
      vals := #[]
  if !vals.isEmpty then throwError "incomplete packed control"
  mkListLit (mkConst `Stitch.Packed.Fast.Six) ms.toList

elab "fastMass% " "[" xs:num,* "]" : term => do
  let vals := xs.getElems.map fun x =>
    mkApp (mkConst `Int.ofNat) (mkRawNatLit x.getNat)
  mkArrayLit (mkConst `Int) vals.toList
end Stitch.Packed.Fast
