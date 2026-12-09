import Mathlib.Algebra.Quandle
import Mathlib.Data.Finite.Defs
import Mathlib.GroupTheory.Subgroup.Center

/-- The subgroup of all permutations preserving the rack operation. The paper
writes `x ◁ y` for `Shelf.act y x`. -/
def MilitaruQ2.fullAut (X : Type*) [Shelf X] : Subgroup (Equiv.Perm X) where
  carrier := {f | ∀ x y, f (Shelf.act x y) = Shelf.act (f x) (f y)}
  one_mem' := fun _ _ => rfl
  mul_mem' {f g} hf hg := fun x y => by
    change f (g (Shelf.act x y)) = Shelf.act (f (g x)) (f (g y))
    rw [show g (Shelf.act x y) = Shelf.act (g x) (g y) from hg x y,
      show f (Shelf.act (g x) (g y)) = _ from hf (g x) (g y)]
  inv_mem' {f} hf := fun x y => f.injective <| by
    change f (f.symm (Shelf.act x y)) = f (Shelf.act (f.symm x) (f.symm y))
    rw [hf, f.apply_symm_apply, f.apply_symm_apply, f.apply_symm_apply]

/-- The realization assertion in Militaru's Question 2, with both alternatives. -/
def wishpool_target_prop : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Subgroup.center G = ⊥ →
    (∃ (X : Type) (r : Rack X),
      Finite X ∧ Nonempty (G ≃* @MilitaruQ2.fullAut X r.toShelf)) ∨
    (∃ (X : Type) (q : Quandle X),
      Finite X ∧ Nonempty (G ≃* @MilitaruQ2.fullAut X q.toRack.toShelf))
