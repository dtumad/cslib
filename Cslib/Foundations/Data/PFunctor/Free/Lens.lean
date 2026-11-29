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
universe.
-/

@[expose] public section

universe uA uB uA₂ uB₂ uA₃ uB₃ v

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB₂}} {R : PFunctor.{uA₃, uB₃}}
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

/-- `mapLens_bind` for the monadic `>>=`, when the two result types lie in one universe. -/
@[simp]
theorem mapLens_bind' {α β : Type v} (l : Lens P Q) (x : P.FreeM α) (f : α → P.FreeM β) :
    (x >>= f).mapLens l = x.mapLens l >>= fun a => (f a).mapLens l := mapLens_bind l x f

/-- Relabelling a program along a lens commutes with mapping its results. -/
@[simp]
theorem mapLens_map (l : Lens P Q) (f : α → β) (x : P.FreeM α) :
    (x.map f).mapLens l = (x.mapLens l).map f := by
  induction x with
  | pure _ => rfl
  | lift_bind a cont ih => exact congrArg (FreeM.liftBind (l.toFunA a)) (funext fun d => ih _)

/-- `mapLens_map` for the functorial `<$>`, when the two result types lie in one universe. -/
@[simp]
theorem mapLens_map' {α β : Type v} (l : Lens P Q) (f : α → β) (x : P.FreeM α) :
    (f <$> x).mapLens l = f <$> x.mapLens l := mapLens_map l f x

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

/-- `FreeM.mapLens l` is a morphism of monads. -/
theorem isMonadHom_mapLens (l : Lens P Q) : Cslib.IsMonadHom P.FreeM Q.FreeM (FreeM.mapLens l) :=
  .mk' (mapLens_pure l) (mapLens_bind' l)

end PFunctor.FreeM
