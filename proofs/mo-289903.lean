import OMAStatements.S_mo_289903
import Mathlib

namespace OMA.Aux289903

open CategoryTheory Limits HomotopicalAlgebra Opposite OMA.S_mo_289903

def mkModel (C : Type*) [Category C] [HasFiniteLimits C] [HasFiniteColimits C]
    (W : CategoryWithCofibrations C) (F : CategoryWithFibrations C)
    (Q : CategoryWithWeakEquivalences C)
    (hW : W.cofibrations = MorphismProperty.isomorphisms C)
    (hF : F.fibrations = ⊤) (hQ : Q.weakEquivalences = ⊤) : ModelCategory C :=
  letI := W
  letI := F
  letI := Q
  { categoryWithFibrations := F
    categoryWithCofibrations := W
    categoryWithWeakEquivalences := Q
    cm1a := inferInstance
    cm1b := inferInstance
    cm2 := by
      show (Q.weakEquivalences).HasTwoOutOfThreeProperty
      rw [hQ]; infer_instance
    cm3a := by
      show (Q.weakEquivalences).IsStableUnderRetracts
      rw [hQ]; exact ⟨fun _ _ => trivial⟩
    cm3b := by
      show (F.fibrations).IsStableUnderRetracts
      rw [hF]; exact ⟨fun _ _ => trivial⟩
    cm3c := by
      show (W.cofibrations).IsStableUnderRetracts
      rw [hW]; infer_instance
    cm4a := by
      intro A B X Y i p hi _ _
      have : IsIso i := by
        have h : W.cofibrations i := hi.mem
        rw [hW] at h
        exact h
      infer_instance
    cm4b := by
      intro A B X Y i p hi _ _
      have : IsIso i := by
        have h : W.cofibrations i := hi.mem
        rw [hW] at h
        exact h
      infer_instance
    cm5a := ⟨fun {X Y} f => ⟨⟨X, 𝟙 X, f, Category.id_comp _,
      by
        show W.cofibrations (𝟙 X) ∧ Q.weakEquivalences (𝟙 X)
        rw [hW, hQ]; exact ⟨MorphismProperty.id_mem _ _, trivial⟩,
      by
        show F.fibrations f
        rw [hF]; trivial⟩⟩⟩
    cm5b := ⟨fun {X Y} f => ⟨⟨X, 𝟙 X, f, Category.id_comp _,
      by
        show W.cofibrations (𝟙 X)
        rw [hW]; exact MorphismProperty.id_mem _ _,
      by
        show F.fibrations f ∧ Q.weakEquivalences f
        rw [hF, hQ]; exact ⟨trivial, trivial⟩⟩⟩⟩ }


def O0 : ThinOperad where
  operations := fun n => n = 1
  unit := rfl
  substitute := by
    intro n k hn hk
    subst hn
    simpa using hk 0

lemma h0 : IsIdentityOperad O0 := fun _ => Iff.rfl

lemma not_reedy : ¬ ReedyCofibrant h0 (bar h0 True) := by
  intro hR
  have h1 := hR 0
  letI := algebraColimits h0
  have hiso : IsIso (latchingMap (bar h0 True) 0) := by
    have h2 : (MorphismProperty.isomorphisms Prop)
        ((algebraEquivalence h0).functor.map (latchingMap (bar h0 True) 0)) := h1
    have : IsIso ((algebraEquivalence h0).functor.map (latchingMap (bar h0 True) 0)) := h2
    exact isIso_of_reflects_iso _ (algebraEquivalence h0).functor
  have hE : IsEmpty (LatchingIndex 0) :=
    ⟨fun A => by
      have := A.prop.2
      simp at this⟩
  let F : Algebra O0 := (algebraEquivalence h0).inverse.obj False
  let c : Cocone (latchingForget 0 ⋙ bar h0 True) :=
    { pt := F
      ι := { app := fun A => (hE.false A).elim } }
  have key : (colimit (latchingForget 0 ⋙ bar h0 True)) ⟶ F := colimit.desc _ c
  have t : (bar h0 True).obj (op (SimplexCategory.mk 0)) ⟶ F := inv (latchingMap (bar h0 True) 0) ≫ key
  have : True → False := fun x => (t.down.down (by exact x) : False)
  exact this trivial

def algModel : ModelCategory (Algebra O0) :=
  letI : HasFiniteColimits (Algebra O0) := by
    have := algebraColimits h0
    infer_instance
  letI : HasFiniteLimits (Algebra O0) := by
    have : HasLimitsOfShape.{0,0} (Discrete PEmpty) Prop := inferInstance
    exact ⟨fun J _ _ => Adjunction.hasLimitsOfShape_of_equivalence (algebraEquivalence h0).functor⟩
  mkModel (Algebra O0) (algebraCof h0) (algebraFib h0) (algebraWeq h0)
    (by
      ext X Y f
      constructor
      · intro h
        have h2 : IsIso ((algebraEquivalence h0).functor.map f) := h
        exact (isIso_of_reflects_iso f (algebraEquivalence h0).functor)
      · intro h
        have : IsIso f := h
        exact (inferInstance : IsIso ((algebraEquivalence h0).functor.map f)))
    (by ext X Y f; exact ⟨fun _ => trivial, fun _ => trivial⟩)
    (by ext X Y f; exact ⟨fun _ => trivial, fun _ => trivial⟩)

theorem main_proof : type_of% @OMA.S_mo_289903.main := by
  exact ⟨mkModel Prop cof fib weq rfl rfl rfl, O0, h0, algModel, rfl, rfl, rfl, rfl, rfl, rfl, not_reedy⟩

end OMA.Aux289903

theorem OMA.solution : type_of% @OMA.S_mo_289903.main := OMA.Aux289903.main_proof
