import OMAStatements.S_mo_491111
import Mathlib

open OMA.S_mo_491111

namespace OMA.Aux491111

def isoRefl (G : GroupTable) : TableIso G G :=
  ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩

def isoSymm {G H : GroupTable} (e : TableIso G H) : TableIso H G where
  toEquiv := e.toEquiv.symm
  map_one := by rw [Equiv.symm_apply_eq, e.map_one]
  map_mul := fun x y => by
    rw [Equiv.symm_apply_eq, e.map_mul]
    simp

def isoTrans {G H K : GroupTable} (e : TableIso G H) (f : TableIso H K) : TableIso G K where
  toEquiv := e.toEquiv.trans f.toEquiv
  map_one := by simp [e.map_one, f.map_one]
  map_mul := fun x y => by simp [e.map_mul, f.map_mul]

def isoSetoid : Setoid GroupTable where
  r G H := Nonempty (TableIso G H)
  iseqv := ⟨fun G => ⟨isoRefl G⟩, fun ⟨e⟩ => ⟨isoSymm e⟩, fun ⟨e⟩ ⟨f⟩ => ⟨isoTrans e f⟩⟩

theorem cardReps : HasCardinalReps := by
  refine ⟨fun X => (Cardinal.mk X).out, fun X => ⟨(Cardinal.outMkEquiv).symm⟩, ?_⟩
  intro X Y ⟨e⟩
  show (Cardinal.mk X).out = (Cardinal.mk Y).out
  rw [Cardinal.mk_congr e]

theorem symReps : HasSymGroupReps := by
  refine ⟨fun G => (Quotient.mk isoSetoid G).out, ?_, ?_⟩
  · intro G _
    have h : isoSetoid.r (Quotient.mk isoSetoid G).out G := Quotient.mk_out (s := isoSetoid) G
    obtain ⟨e⟩ := h
    exact ⟨isoSymm e⟩
  · intro G H _ _ h
    show (Quotient.mk isoSetoid G).out = (Quotient.mk isoSetoid H).out
    rw [Quotient.sound (s := isoSetoid) h]

end OMA.Aux491111

theorem OMA.solution : type_of% @OMA.S_mo_491111.main := by
  intro _ _
  exact ⟨fun _ => OMA.Aux491111.symReps, fun _ => OMA.Aux491111.cardReps⟩
