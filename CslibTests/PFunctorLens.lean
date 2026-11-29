/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

import Cslib.Foundations.Data.PFunctor.Free.Lens

/-! Tests for lenses between polynomial functors and for relabelling free programs along them. -/

universe uA uB uA₂ uB₂ uA₃ uB₃ u v

namespace CslibTests.PFunctorLens

open PFunctor

variable {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB₂}} {R : PFunctor.{uA₃, uB₃}}
  {α : Type u} {β : Type v}

/-! ### Lenses -/

example (l : Lens P Q) : ((Lens.id Q).comp l).comp (Lens.id P) = l := by simp

-- The operation `n` has responses in `Fin (n + 1)`: the response type depends on the operation.
private abbrev sized : PFunctor := ⟨Nat, fun n => Fin (n + 1)⟩

-- Perform `n + 1` instead of `n`, and subtract one from a positive response.
private def offset : Lens sized sized :=
  ⟨Nat.succ, fun (n : Nat) b => (0 : Fin (n + 1)).predAbove b⟩

example : (offset.comp offset).toFunA 0 = 2 := rfl

/-! ### Relabelling free programs -/

-- Relabelling unfolds on a node: the operation is translated, and the response is translated back.
example (k : Fin 3 → sized.FreeM Nat) :
    (FreeM.liftBind (P := sized) 2 k).mapLens offset =
      FreeM.liftBind (P := sized) 3 fun b => (k ((0 : Fin 3).predAbove b)).mapLens offset := rfl

-- Sequencing and mapping commute with relabelling when the result universes are independent.
example (l : Lens P Q) (x : P.FreeM α) (f : α → P.FreeM β) (g : β → α) :
    ((x.bind f).map g).mapLens l = (x.mapLens l).bind fun a => ((f a).mapLens l).map g := by
  simp

-- When the universes agree, simplification uses the usual monad API.
example (l : Lens P Q) (x : P.FreeM α) (f : α → P.FreeM α) (g : α → α) :
    (g <$> (x >>= f)).mapLens l = x.mapLens l >>= fun a => g <$> (f a).mapLens l := by
  simp

example (l : Lens P Q) (x : P.FreeM α) (f : α → P.FreeM α) :
    (x >>= f).mapLens l = x.mapLens l >>= fun a => (f a).mapLens l :=
  (FreeM.isMonadHom_mapLens l).map_bind x f

-- The dependent response type must not prevent simp from finding the equation for one operation.
example (n : Nat) :
    (FreeM.lift (P := sized) n).mapLens offset =
      (FreeM.lift (P := sized) (offset.toFunA n)).map (offset.toFunB n) := by
  simp

example (l₂ : Lens Q R) (l₁ : Lens P Q) (x : P.FreeM α) :
    ((x.mapLens (Lens.id P)).mapLens l₁).mapLens l₂ = x.mapLens (l₂.comp l₁) := by
  simp

-- The result type may live in a universe above the responses.
example (x : sized.FreeM (ULift.{1} Nat)) :
    (x.mapLens offset).mapLens offset = x.mapLens (offset.comp offset) :=
  FreeM.mapLens_mapLens _ _ _

/-! ### Interpreting relabelled programs -/

-- The handler answers the translated operation, and the lens translates its response back.
example (x : sized.FreeM Nat) :
    (x.mapLens offset).liftM (fun n => some (Fin.last n)) =
      x.liftM (fun n => some (offset.toFunB n (Fin.last (offset.toFunA n)))) :=
  FreeM.liftM_mapLens offset _ x

-- The operation `1` becomes `2`, whose last response `2` is sent back to `1`.
example : ((FreeM.lift (P := sized) 1).mapLens offset).liftM (fun n => some (Fin.last n)) =
    some 1 := rfl

-- A handler of a sum that answers the two summands differently.
private def answer : (a : (sized + sized).A) → Option ((sized + sized).B a)
  | .inl n => some (Fin.last n)
  | .inr n => some (0 : Fin (n + 1))

-- A program relabelled into one summand is answered by that summand's part of the handler.
example : ((FreeM.lift (P := sized) 1).mapLens Lens.inl).liftM answer = some 1 := rfl
example : ((FreeM.lift (P := sized) 1).mapLens Lens.inr).liftM answer = some 0 := rfl

-- No monad laws are needed for the injections.
example {Q : PFunctor.{uA₂, uB}} {m : Type uB → Type v} [Monad m] {γ : Type uB}
    (interp : (a : (P + Q).A) → m ((P + Q).B a)) (x : Q.FreeM γ) :
    (x.mapLens Lens.inr).liftM interp = x.liftM fun a => interp (.inr a) :=
  FreeM.liftM_mapLens_inr interp x

end CslibTests.PFunctorLens
