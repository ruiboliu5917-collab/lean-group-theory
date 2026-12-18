module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Map

public section

/-! Elementary group theory using mathlib's subgroup and quotient constructions. -/

namespace GroupTheoryProject

variable {G H : Type*} [Group G] [Group H]

section Intersections

variable (A B C : Subgroup G)

theorem mem_intersection (x : G) : x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B := by
  rfl

theorem intersection_comm : A ⊓ B = B ⊓ A := by
  ext x
  exact and_comm

theorem intersection_assoc : (A ⊓ B) ⊓ C = A ⊓ (B ⊓ C) := by
  ext x
  exact and_assoc

theorem intersection_greatest (hA : C ≤ A) (hB : C ≤ B) : C ≤ A ⊓ B := by
  intro x hx
  exact ⟨hA hx, hB hx⟩

theorem preimage_intersection (f : G →* H) (A B : Subgroup H) :
    (A ⊓ B).comap f = A.comap f ⊓ B.comap f := by
  ext x
  rfl

end Intersections

section Homomorphisms

variable (f : G →* H)

theorem kernel_normal : f.ker.Normal := inferInstance

theorem kernel_membership (x : G) : x ∈ f.ker ↔ f x = 1 := by
  rfl

theorem range_membership (y : H) : y ∈ f.range ↔ ∃ x : G, f x = y := by
  rfl

theorem kernel_eq_bot_of_injective (hf : Function.Injective f) : f.ker = ⊥ := by
  ext x
  simp only [MonoidHom.mem_ker, Subgroup.mem_bot]
  constructor
  · intro h
    apply hf
    simpa using h
  · intro h
    rw [h, map_one]

theorem injective_of_kernel_eq_bot (hk : f.ker = ⊥) : Function.Injective f := by
  intro x y h
  have hxy : x * y⁻¹ ∈ f.ker := by
    change f (x * y⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  rw [hk, Subgroup.mem_bot] at hxy
  exact mul_inv_eq_one.mp hxy

theorem injective_iff_kernel_eq_bot : Function.Injective f ↔ f.ker = ⊥ :=
  ⟨kernel_eq_bot_of_injective f, injective_of_kernel_eq_bot f⟩

theorem surjective_iff_range_eq_top : Function.Surjective f ↔ f.range = ⊤ := by
  constructor
  · intro hf
    ext y
    simp only [Subgroup.mem_top, iff_true]
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, rfl⟩
  · intro hr y
    have hy : y ∈ f.range := by rw [hr]; trivial
    exact hy

end Homomorphisms

section FirstIsomorphism

variable (f : G →* H)

/-- The map induced by f from the quotient by its kernel to its image. -/
def inducedMap : G ⧸ f.ker →* f.range :=
  QuotientGroup.lift f.ker f.rangeRestrict (by
    intro x hx
    apply Subtype.ext
    exact hx)

theorem inducedMap_mk (x : G) : inducedMap f (QuotientGroup.mk x) = f.rangeRestrict x := by
  rfl

theorem inducedMap_injective : Function.Injective (inducedMap f) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro x y h
  apply Quotient.sound'
  rw [QuotientGroup.leftRel_apply]
  change f (x⁻¹ * y) = 1
  have hxy : f x = f y := congrArg Subtype.val h
  rw [map_mul, map_inv, hxy, inv_mul_cancel]

theorem inducedMap_surjective : Function.Surjective (inducedMap f) := by
  rintro ⟨y, x, rfl⟩
  exact ⟨QuotientGroup.mk x, rfl⟩

/-- First isomorphism theorem, built from the induced homomorphism. -/
noncomputable def firstIsomorphism : G ⧸ f.ker ≃* f.range :=
  MulEquiv.ofBijective (inducedMap f) ⟨inducedMap_injective f, inducedMap_surjective f⟩

theorem firstIsomorphism_mk (x : G) :
    firstIsomorphism f (QuotientGroup.mk x) = f.rangeRestrict x := by
  rfl

end FirstIsomorphism

#print axioms GroupTheoryProject.injective_iff_kernel_eq_bot
#print axioms GroupTheoryProject.surjective_iff_range_eq_top
#print axioms GroupTheoryProject.firstIsomorphism

end GroupTheoryProject
