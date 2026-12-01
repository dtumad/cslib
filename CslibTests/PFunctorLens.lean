/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

import Cslib.Foundations.Data.PFunctor.Free.Lens

/-! Tests for lenses between polynomial functors and for relabelling free programs along them. -/

universe uA₁ uB₁ uA₂ uB₂ uA₃ uB₃ uA₄ uB₄ u v w

namespace CslibTests.PFunctorLens

open PFunctor

variable {P : PFunctor.{uA₁, uB₁}} {Q : PFunctor.{uA₂, uB₂}} {R : PFunctor.{uA₃, uB₃}}
  {S : PFunctor.{uA₄, uB₄}} {α : Type u} {β : Type v}

/-! ### Lenses -/

example (l : Lens P Q) : ((Lens.id Q).comp l).comp (Lens.id P) = l := by simp

-- The operation `n` has responses in `Fin (n + 1)`: the response type depends on the operation.
private abbrev sized : PFunctor := ⟨Nat, fun n => Fin (n + 1)⟩

-- Perform `n + 1` instead of `n`, and subtract one from a positive response.
private def offset : Lens sized sized :=
  ⟨Nat.succ, fun (n : Nat) b => (0 : Fin (n + 1)).predAbove b⟩

example : (offset.comp offset).toFunA 0 = 2 := rfl

-- The sum of two lenses acts on each summand by its own lens: `offset` on the left operations,
-- and nothing on the right ones.
example : (Lens.sumMap offset (Lens.id sized)).toFunA (.inl 0) = .inl 1 := rfl

example : (Lens.sumMap offset (Lens.id sized)).toFunA (.inr 0) = .inr 0 := rfl

example (b : Fin 4) :
    (Lens.sumMap offset (Lens.id sized)).toFunB (.inl 2) b = (0 : Fin 3).predAbove b := rfl

-- The summands of the source share one direction universe, those of the target another.
example {Q : PFunctor.{uA₂, uB₁}} {S : PFunctor.{uA₄, uB₃}} (l₁ : Lens P R) (l₂ : Lens Q S) :
    (Lens.sumMap l₁ l₂).comp Lens.inl = Lens.inl.comp l₁ :=
  Lens.sumMap_comp_inl.{uA₁, uB₁, uA₂, uA₃, uB₃, uA₄} l₁ l₂

example {Q : PFunctor.{uA₂, uB₁}} {S : PFunctor.{uA₄, uB₃}} (l₁ : Lens P R) (l₂ : Lens Q S) :
    (Lens.sumMap l₁ l₂).comp Lens.inr = Lens.inr.comp l₂ :=
  Lens.sumMap_comp_inr.{uA₁, uB₁, uA₂, uA₃, uB₃, uA₄} l₁ l₂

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
example {Q : PFunctor.{uA₂, uB₁}} {m : Type uB₁ → Type w} [Monad m] {γ : Type uB₁}
    (interp : (a : (P + Q).A) → m ((P + Q).B a)) (x : Q.FreeM γ) :
    (x.mapLens Lens.inr).liftM interp = x.liftM fun a => interp (.inr a) :=
  FreeM.liftM_mapLens_inr interp x

/-! ### Universe generality

Each declaration is used with its universe parameters written out, at pairwise distinct universes.
An example stops compiling if a change identifies two of the universes, replaces one by a `max`,
or reorders the parameters. -/

-- A lens relates two polynomial functors with four independent universes.
example : Type (max uA₁ uB₁ uA₂ uB₂) := Lens.{uA₁, uB₁, uA₂, uB₂} P Q

example (f : P.A → Q.A) (g : ∀ a, Q.B (f a) → P.B a) : Lens P Q :=
  Lens.mk.{uA₁, uB₁, uA₂, uB₂} f g

example (l : Lens P Q) : P.A → Q.A := Lens.toFunA.{uA₁, uB₁, uA₂, uB₂} l

example (l : Lens P Q) (a : P.A) : Q.B (l.toFunA a) → P.B a :=
  Lens.toFunB.{uA₁, uB₁, uA₂, uB₂} l a

example : Lens P P := Lens.id.{uA₁, uB₁} P

example (l : Lens Q R) (l' : Lens P Q) : Lens P R :=
  Lens.comp.{uA₁, uB₁, uA₂, uB₂, uA₃, uB₃} l l'

example (f : Lens P Q) : (Lens.id Q).comp f = f := Lens.id_comp.{uA₁, uB₁, uA₂, uB₂} f

example (f : Lens P Q) : f.comp (Lens.id P) = f := Lens.comp_id.{uA₁, uB₁, uA₂, uB₂} f

example (l : Lens R S) (l' : Lens Q R) (l'' : Lens P Q) :
    (l.comp l').comp l'' = l.comp (l'.comp l'') :=
  Lens.comp_assoc.{uA₁, uB₁, uA₂, uB₂, uA₃, uB₃, uA₄, uB₄} l l' l''

-- The summands share one direction universe, as `P + Q` requires, and their position universes
-- stay independent.
example (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₁}) :
    Lens P (P + Q : PFunctor.{max uA₁ uA₂, uB₁}) := Lens.inl.{uA₁, uB₁, uA₂}

example (P : PFunctor.{uA₁, uB₁}) (Q : PFunctor.{uA₂, uB₁}) :
    Lens Q (P + Q : PFunctor.{max uA₁ uA₂, uB₁}) := Lens.inr.{uA₁, uB₁, uA₂}

-- The result type of a relabelled program has its own universe.
example (l : Lens P Q) (x : P.FreeM α) : Q.FreeM α := FreeM.mapLens.{uA₁, uB₁, uA₂, uB₂, u} l x

example (l : Lens P Q) (x : α) : (pure x : P.FreeM α).mapLens l = pure x :=
  FreeM.mapLens_pure.{uA₁, uB₁, uA₂, uB₂, u} l x

example (l : Lens P Q) (a : P.A) (rest : P.B a → P.FreeM α) :
    (FreeM.liftBind a rest).mapLens l =
      FreeM.liftBind (l.toFunA a) fun d => (rest (l.toFunB a d)).mapLens l :=
  FreeM.mapLens_liftBind.{uA₁, uB₁, uA₂, uB₂, u} l a rest

example (l : Lens P Q) (a : P.A) :
    (FreeM.lift a).mapLens l = (FreeM.lift (l.toFunA a)).map (l.toFunB a) :=
  FreeM.mapLens_lift.{uA₁, uB₁, uA₂, uB₂} l a

-- The heterogeneous laws let the two result types live in different universes.
example (l : Lens P Q) (x : P.FreeM α) (f : α → P.FreeM β) :
    (x.bind f).mapLens l = (x.mapLens l).bind fun a => (f a).mapLens l :=
  FreeM.mapLens_bind.{uA₁, uB₁, uA₂, uB₂, u, v} l x f

example (l : Lens P Q) (f : α → β) (x : P.FreeM α) :
    (x.map f).mapLens l = (x.mapLens l).map f :=
  FreeM.mapLens_map.{uA₁, uB₁, uA₂, uB₂, u, v} l f x

-- The laws for `>>=` and `<$>` need both result types in one universe, as `Monad` does.
example {α β : Type u} (l : Lens P Q) (x : P.FreeM α) (f : α → P.FreeM β) :
    (x >>= f).mapLens l = x.mapLens l >>= fun a => (f a).mapLens l :=
  FreeM.mapLens_bind'.{uA₁, uB₁, uA₂, uB₂, u} l x f

example {α β : Type u} (l : Lens P Q) (f : α → β) (x : P.FreeM α) :
    (f <$> x).mapLens l = f <$> x.mapLens l :=
  FreeM.mapLens_map'.{uA₁, uB₁, uA₂, uB₂, u} l f x

example (x : P.FreeM α) : x.mapLens (Lens.id P) = x := FreeM.mapLens_id.{uA₁, uB₁, u} x

example (l₂ : Lens Q R) (l₁ : Lens P Q) (x : P.FreeM α) :
    (x.mapLens l₁).mapLens l₂ = x.mapLens (l₂.comp l₁) :=
  FreeM.mapLens_mapLens.{uA₁, uB₁, uA₂, uB₂, uA₃, uB₃, u} l₂ l₁ x

-- The two free monads are compared on result types of one universe, which is arbitrary.
example (l : Lens P Q) :
    Cslib.IsMonadHom (PFunctor.FreeM.{u} P) (PFunctor.FreeM.{u} Q) (FreeM.mapLens l) :=
  FreeM.isMonadHom_mapLens.{uA₁, uB₁, uA₂, uB₂, u} l

-- `FreeM.liftM` needs the result type in the direction universe `uB₁` of `P`. The directions of
-- `Q` keep their own universe here.
example {γ : Type uB₁} (l : Lens P Q) (x : P.FreeM γ) :
    x.mapLens l = x.liftM fun a => (FreeM.lift (l.toFunA a)).map (l.toFunB a) :=
  FreeM.mapLens_eq_liftM.{uA₁, uB₁, uA₂, uB₂} l x

-- A handler of `Q` in a monad on `Type uB₁` makes `Q` share the direction universe of `P`. The
-- position universes and the universe `w` of the monad's values stay independent.
example {Q : PFunctor.{uA₂, uB₁}} {m : Type uB₁ → Type w} [Monad m] [LawfulMonad m]
    {γ : Type uB₁} (l : Lens P Q) (interp : (a : Q.A) → m (Q.B a)) (x : P.FreeM γ) :
    (x.mapLens l).liftM interp = x.liftM fun a => l.toFunB a <$> interp (l.toFunA a) :=
  FreeM.liftM_mapLens.{uA₁, uB₁, uA₂, w} l interp x

example {Q : PFunctor.{uA₂, uB₁}} {m : Type uB₁ → Type w} [Monad m] {γ : Type uB₁}
    (interp : (a : (P + Q).A) → m ((P + Q).B a)) (x : P.FreeM γ) :
    (x.mapLens Lens.inl).liftM interp = x.liftM fun a => interp (.inl a) :=
  FreeM.liftM_mapLens_inl.{uA₁, uB₁, uA₂, w} interp x

example {Q : PFunctor.{uA₂, uB₁}} {m : Type uB₁ → Type w} [Monad m] {γ : Type uB₁}
    (interp : (a : (P + Q).A) → m ((P + Q).B a)) (x : Q.FreeM γ) :
    (x.mapLens Lens.inr).liftM interp = x.liftM fun a => interp (.inr a) :=
  FreeM.liftM_mapLens_inr.{uA₁, uB₁, uA₂, w} interp x

end CslibTests.PFunctorLens
