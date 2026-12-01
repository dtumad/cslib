/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import Cslib.Foundations.Data.PFunctor.Basic

/-!
# Lenses between polynomial functors

A lens from `P` to `Q` is a morphism of polynomial functors. It consists of a map `toFunA` from
the positions `P.A` to the positions `Q.A` and, for each position `a` of `P`, a map `toFunB a`
from the directions `Q.B (toFunA a)` back to the directions `P.B a`. When positions are read as
operations and the directions at a position as the possible responses, a lens translates each
operation of `P` into an operation of `Q` and translates the response back.

A lens in this sense is not the lens of record access, which pairs a getter with a setter: that
is the special case of a lens between two monomials.

## Main definitions

* `PFunctor.Lens`: lenses between polynomial functors.
* `PFunctor.Lens.id`, `PFunctor.Lens.comp`: the identity lens and the composition of lenses.
* `PFunctor.Lens.inl`, `PFunctor.Lens.inr`: the injections of `P` and of `Q` into `P + Q`.
* `PFunctor.Lens.sumMap`: the sum of two lenses, from `P + Q` to `R + S`.

## References

* [N. Niu and D. I. Spivak, *Polynomial Functors: A Mathematical Theory of
  Interaction*][NiuSpivak2025], Chapter 3
-/

@[expose] public section

universe uA₁ uB₁ uA₂ uB₂ uA₃ uB₃ uA₄ uB₄

namespace PFunctor

/-- A lens from `P` to `Q`: a forward map on positions and, at each position, a backward map on
directions. -/
structure Lens (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₂}) where
  /-- The forward map on positions, sending each position of `P` to a position of `Q`. -/
  toFunA : P.A → Q.A
  /-- The backward map on directions, pulling a direction of `Q` at `toFunA a` back to a
  direction of `P` at `a`. -/
  toFunB : ∀ a, Q.B (toFunA a) → P.B a

namespace Lens

variable {P : PFunctor.{uA₁, uB₁}} {Q : PFunctor.{uA₂, uB₂}} {R : PFunctor.{uA₃, uB₃}}
  {S : PFunctor.{uA₄, uB₄}}

/-- The identity lens. -/
@[reducible]
protected def id (P : PFunctor) : Lens P P where
  toFunA := fun a => a
  toFunB := fun _ b => b

/-- Composition of lenses: `l.comp l'` is `l'` followed by `l`. -/
def comp (l : Lens Q R) (l' : Lens P Q) : Lens P R where
  toFunA := l.toFunA ∘ l'.toFunA
  toFunB := fun i => (l'.toFunB i) ∘ l.toFunB (l'.toFunA i)

@[simp]
theorem id_comp (f : Lens P Q) : (Lens.id Q).comp f = f := rfl

@[simp]
theorem comp_id (f : Lens P Q) : f.comp (Lens.id P) = f := rfl

theorem comp_assoc (l : Lens R S) (l' : Lens Q R) (l'' : Lens P Q) :
    (l.comp l').comp l'' = l.comp (l'.comp l'') := rfl

section Sum

-- The summands of `P + Q` share one direction universe, as `PFunctor.add` requires.
variable {Q : PFunctor.{uA₂, uB₁}}

/-- The left injection of `P` into the sum `P + Q`. -/
def inl : Lens P (P + Q : PFunctor.{max uA₁ uA₂, uB₁}) where
  toFunA := Sum.inl
  toFunB := fun _ => id

/-- The right injection of `Q` into the sum `P + Q`. -/
def inr : Lens Q (P + Q : PFunctor.{max uA₁ uA₂, uB₁}) where
  toFunA := Sum.inr
  toFunB := fun _ => id

-- The summands of the target `R + S` share one direction universe too, independent of `uB₁`.
variable {R : PFunctor.{uA₃, uB₃}} {S : PFunctor.{uA₄, uB₃}}

/-- The sum of two lenses: `l₁` on the positions of `P` and `l₂` on the positions of `Q`. -/
def sumMap (l₁ : Lens P R) (l₂ : Lens Q S) :
    Lens (P + Q : PFunctor.{max uA₁ uA₂, uB₁}) (R + S : PFunctor.{max uA₃ uA₄, uB₃}) where
  toFunA := Sum.map l₁.toFunA l₂.toFunA
  toFunB
    | .inl a => l₁.toFunB a
    | .inr a => l₂.toFunB a

@[simp]
theorem sumMap_comp_inl (l₁ : Lens P R) (l₂ : Lens Q S) :
    (sumMap l₁ l₂).comp inl = inl.comp l₁ := rfl

@[simp]
theorem sumMap_comp_inr (l₁ : Lens P R) (l₂ : Lens Q S) :
    (sumMap l₁ l₂).comp inr = inr.comp l₂ := rfl

end Sum

end Lens

end PFunctor
