/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Devon Tuma
-/

module

public import Cslib.Foundations.Data.PFunctor.Free
public import Cslib.Foundations.Data.PFunctor.Lens

/-!
# Relabelling free programs along a lens

A lens `l : Lens P Q` turns a program over `P` into a program over `Q`: `FreeM.mapLens l` replaces
each operation `a` of `P` by the operation `l.toFunA a` of `Q`, and continues with the response
translated back by `l.toFunB a`. Relabelling is a morphism of monads (`isMonadHom_mapLens`) and
respects identity and composition of lenses (`mapLens_id`, `mapLens_mapLens`).

`FreeM.mapLens` is defined by recursion on the program, so the result type may live in any
universe. When the result type lives in the universe of the responses of `P`, relabelling is
interpretation into the free monad on `Q` (`mapLens_eq_liftM`), and interpreting a relabelled
program answers each operation of `P` through the lens (`liftM_mapLens`). Along the injections
into a sum `P + Q`, this restricts a handler of the sum to one summand (`liftM_mapLens_inl`,
`liftM_mapLens_inr`).
-/

@[expose] public section

universe uA₁ uB₁ uA₂ uB₂ uA₃ uB₃ v

namespace PFunctor.FreeM

variable {P : PFunctor.{uA₁, uB₁}} {Q : PFunctor.{uA₂, uB₂}} {R : PFunctor.{uA₃, uB₃}}
variable {α β : Type*}

/-- Relabel a program along a lens: each operation `a` of `P` becomes the operation `l.toFunA a`
of `Q`, and its response is translated back by `l.toFunB a` before the program continues. -/
@[implicit_reducible]
protected def mapLens (l : Lens P Q) : P.FreeM α → Q.FreeM α
  | .pure x => .pure x
  | .liftBind a cont => .liftBind (l.toFunA a) fun d => (cont (l.toFunB a d)).mapLens l

@[simp]
theorem mapLens_pure (l : Lens P Q) (x : α) : (pure x : P.FreeM α).mapLens l = pure x := rfl

theorem mapLens_liftBind (l : Lens P Q) (a : P.A) (rest : P.B a → P.FreeM α) :
    (FreeM.liftBind a rest).mapLens l =
      FreeM.liftBind (l.toFunA a) (fun d => (rest (l.toFunB a d)).mapLens l) := rfl

-- `no_index` lets simp find this equation for concrete response types such as `Fin n`.
@[simp]
theorem mapLens_lift (l : Lens P Q) (a : P.A) :
    (lift a).mapLens (α := no_index (P.B a)) l = (lift (l.toFunA a)).map (l.toFunB a) := rfl

/-- Relabelling a program along a lens commutes with sequencing. -/
@[simp]
theorem mapLens_bind (l : Lens P Q) (x : P.FreeM α) (f : α → P.FreeM β) :
    (x.bind f).mapLens l = (x.mapLens l).bind fun a => (f a).mapLens l := by
  induction x with
  | pure _ => rfl
  | lift_bind a cont ih => exact congrArg (FreeM.liftBind (l.toFunA a)) (funext fun d => ih _)

/-- Relabelling a program along a lens commutes with mapping its results. -/
@[simp]
theorem mapLens_map (l : Lens P Q) (f : α → β) (x : P.FreeM α) :
    (x.map f).mapLens l = (x.mapLens l).map f := by
  induction x with
  | pure _ => rfl
  | lift_bind a cont ih => exact congrArg (FreeM.liftBind (l.toFunA a)) (funext fun d => ih _)

@[simp]
theorem mapLens_id (x : P.FreeM α) : x.mapLens (Lens.id P) = x := by
  induction x with
  | pure _ => rfl
  | lift_bind a cont ih => exact congrArg (FreeM.liftBind a) (funext ih)

@[simp]
theorem mapLens_mapLens (l₂ : Lens Q R) (l₁ : Lens P Q) (x : P.FreeM α) :
    (x.mapLens l₁).mapLens l₂ = x.mapLens (l₂.comp l₁) := by
  induction x with
  | pure _ => rfl
  | lift_bind a cont ih =>
    exact congrArg (FreeM.liftBind (l₂.toFunA (l₁.toFunA a))) (funext fun d => ih _)

section Monad

variable {α β : Type v}

/-- `mapLens_bind` for the monadic `>>=`, when the two result types lie in one universe. -/
@[simp]
theorem mapLens_bind' (l : Lens P Q) (x : P.FreeM α) (f : α → P.FreeM β) :
    (x >>= f).mapLens l = x.mapLens l >>= fun a => (f a).mapLens l := mapLens_bind l x f

/-- `mapLens_map` for the functorial `<$>`, when the two result types lie in one universe. -/
@[simp]
theorem mapLens_map' (l : Lens P Q) (f : α → β) (x : P.FreeM α) :
    (f <$> x).mapLens l = f <$> x.mapLens l := mapLens_map l f x

end Monad

/-- `FreeM.mapLens l` is a morphism of monads. -/
theorem isMonadHom_mapLens (l : Lens P Q) : Cslib.IsMonadHom P.FreeM Q.FreeM (FreeM.mapLens l) :=
  .mk' (mapLens_pure l) (mapLens_bind' l)

/-! ### Interpreting relabelled programs -/

/-- Relabelling along a lens is interpretation into the free monad on `Q`, by the handler that
performs the translated operation and translates its response back. -/
theorem mapLens_eq_liftM {α : Type uB₁} (l : Lens P Q) (x : P.FreeM α) :
    x.mapLens l = x.liftM fun a => (lift (l.toFunA a)).map (l.toFunB a) := by
  induction x with
  | pure _ => rfl
  | lift_bind a cont ih => exact congrArg (FreeM.liftBind (l.toFunA a)) (funext fun d => ih _)

section liftM

-- `FreeM.liftM` interprets in a monad on the direction universe, which `P` and `Q` share here.
variable {Q : PFunctor.{uA₂, uB₁}} {m : Type uB₁ → Type v} [Monad m]

/-- Interpreting a relabelled program answers each operation of `P` through the lens: the handler
answers the translated operation, and the lens translates the response back. -/
theorem liftM_mapLens [LawfulMonad m] {α : Type uB₁} (l : Lens P Q)
    (interp : (a : Q.A) → m (Q.B a)) (x : P.FreeM α) :
    (x.mapLens l).liftM interp = x.liftM fun a => l.toFunB a <$> interp (l.toFunA a) := by
  rw [mapLens_eq_liftM, liftM_comp]
  simp only [map_eq_map, liftM_map, liftM_lift]

/-- A program over `P`, relabelled into the sum `P + Q`, is interpreted by the part of the handler
that answers the operations of `P`. No monad laws are needed. -/
theorem liftM_mapLens_inl {α : Type uB₁} (interp : (a : (P + Q).A) → m ((P + Q).B a))
    (x : P.FreeM α) :
    (x.mapLens Lens.inl).liftM interp = x.liftM fun a => interp (.inl a) := by
  induction x with
  | pure _ => rfl
  | lift_bind a cont ih => exact congrArg (interp (.inl a) >>= ·) (funext ih)

/-- A program over `Q`, relabelled into the sum `P + Q`, is interpreted by the part of the handler
that answers the operations of `Q`. No monad laws are needed. -/
theorem liftM_mapLens_inr {α : Type uB₁} (interp : (a : (P + Q).A) → m ((P + Q).B a))
    (x : Q.FreeM α) :
    (x.mapLens Lens.inr).liftM interp = x.liftM fun a => interp (.inr a) := by
  induction x with
  | pure _ => rfl
  | lift_bind a cont ih => exact congrArg (interp (.inr a) >>= ·) (funext ih)

end liftM

end PFunctor.FreeM
