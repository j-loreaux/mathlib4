/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Algebra.Group.InjSurj
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Pos.Order
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Algebra.Ring.InjSurj

import Mathlib.Tactic.TermCongr

/-!
# Algebraic structures on the type of positive elements
-/

@[expose] public section
assert_not_exists IsOrderedMonoid

variable {α : Type*}

namespace Pos

section Add
variable [AddZeroClass α] [Preorder α] [AddLeftStrictMono α]

instance add : Add (Pos α) where
  add x y := ⟨x + y, add_pos x.val_pos y.val_pos⟩

@[simp, norm_cast]
protected theorem coe_add (a b : Pos α) : ((a + b : Pos α) : α) = a + b := rfl

@[simp]
theorem mk_add_mk {x y : α} (hx : 0 < x) (hy : 0 < y) :
    (⟨x, hx⟩ : Pos α) + ⟨y, hy⟩ = ⟨x + y, add_pos hx hy⟩ :=
  rfl

instance [IsLeftCancelAdd α] : IsLeftCancelAdd (Pos α) where
  add_left_cancel _ _ _ eq := Pos.ext (add_left_cancel congr(Pos.val $eq))

instance [IsRightCancelAdd α] : IsRightCancelAdd (Pos α) where
  add_right_cancel _ _ _ eq := Pos.ext (add_right_cancel congr(Pos.val $eq))

instance [IsCancelAdd α] : IsCancelAdd (Pos α) where

instance addLeftStrictMono : AddLeftStrictMono (Pos α) :=
  ⟨fun x y z h ↦ show x.val + y.val < x.val + z.val by have := coe_lt_coe.mpr h; gcongr⟩

instance addRightStrictMono [AddRightStrictMono α] : AddRightStrictMono (Pos α) :=
  ⟨fun x y z h ↦ show y.val + x.val < z.val + x.val by have := coe_lt_coe.mpr h; gcongr⟩

instance addLeftMono [AddLeftMono α] : AddLeftMono (Pos α) :=
  ⟨fun x y z h ↦ show x.val + y.val ≤ x.val + z.val by have := coe_le_coe.mpr h; gcongr⟩

instance addRightMono [AddRightMono α] : AddRightMono (Pos α) :=
  ⟨fun x y z h ↦ show y.val + x.val ≤ z.val + x.val by have := coe_le_coe.mpr h; gcongr⟩

instance addLeftReflectLT [AddLeftReflectLT α] : AddLeftReflectLT (Pos α) :=
  ⟨fun x y z h ↦
    coe_lt_coe.mp <| lt_of_add_lt_add_left (show x.val + y.val < x.val + z.val from h)⟩

instance addRightReflectLT [AddRightReflectLT α] : AddRightReflectLT (Pos α) :=
  ⟨fun x y z h ↦
    coe_lt_coe.mp <| lt_of_add_lt_add_right (show y.val + x.val < z.val + x.val from h)⟩

instance addLeftReflectLE [AddLeftReflectLE α] : AddLeftReflectLE (Pos α) :=
  ⟨fun {x y z} h ↦
    coe_le_coe.mp <| le_of_add_le_add_left (show x.val + y.val ≤ x.val + z.val from h)⟩

instance addRightReflectLE [AddRightReflectLE α] : AddRightReflectLE (Pos α) :=
  ⟨fun {x y z} h ↦
    coe_le_coe.mp <| le_of_add_le_add_right (show y.val + x.val ≤ z.val + x.val from h)⟩

end Add

instance addSemigroup [AddMonoid α] [Preorder α] [AddLeftStrictMono α] :
    AddSemigroup (Pos α) :=
  fast_instance% val_injective.addSemigroup _ Pos.coe_add

instance addCommSemigroup [AddCommMonoid α] [Preorder α] [AddLeftStrictMono α] :
    AddCommSemigroup (Pos α) :=
  fast_instance% val_injective.addCommSemigroup _ Pos.coe_add

instance addLeftCancelSemigroup [AddLeftCancelMonoid α] [Preorder α] [AddLeftStrictMono α] :
    AddLeftCancelSemigroup (Pos α) :=
  fast_instance% val_injective.addLeftCancelSemigroup _ Pos.coe_add

instance addRightCancelSemigroup [AddRightCancelMonoid α] [Preorder α] [AddLeftStrictMono α] :
    AddRightCancelSemigroup (Pos α) :=
  fast_instance% val_injective.addRightCancelSemigroup _ Pos.coe_add

section One
variable [Zero α] [One α] [PartialOrder α] [ZeroLEOneClass α] [NeZero (1 : α)]

instance one : One (Pos α) where
  one := ⟨1, zero_lt_one⟩

@[simp, norm_cast]
protected theorem coe_one : ((1 : Pos α) : α) = 1 := rfl

@[simp]
theorem mk_eq_one {x : α} (hx : 0 < x) : (⟨x, hx⟩ : Pos α) = 1 ↔ x = 1 := Pos.ext_iff

end One

section Mul
variable [MulZeroClass α] [Preorder α] [PosMulStrictMono α]

instance mul : Mul (Pos α) where
  mul x y := ⟨x * y, mul_pos x.val_pos y.val_pos⟩

@[simp, norm_cast]
protected theorem coe_mul (a b : Pos α) : ((a * b : Pos α) : α) = a * b := rfl

@[simp]
theorem mk_mul_mk {x y : α} (hx : 0 < x) (hy : 0 < y) :
    (⟨x, hx⟩ : Pos α) * ⟨y, hy⟩ = ⟨x * y, mul_pos hx hy⟩ :=
  rfl

end Mul

instance semigroup [SemigroupWithZero α] [Preorder α] [PosMulStrictMono α] :
    Semigroup (Pos α) :=
  fast_instance% val_injective.semigroup _ Pos.coe_mul

instance distrib [NonUnitalNonAssocSemiring α] [Preorder α] [AddLeftStrictMono α]
    [PosMulStrictMono α] : Distrib (Pos α) :=
  fast_instance% val_injective.distrib _ Pos.coe_add Pos.coe_mul

section Pow
variable [MonoidWithZero α] [PartialOrder α] [PosMulStrictMono α] [ZeroLEOneClass α]

instance pow : Pow (Pos α) ℕ where
  pow x n := ⟨x.val ^ n, pow_pos x.val_pos n⟩

@[simp, norm_cast]
protected theorem coe_pow (a : Pos α) (n : ℕ) : ((a ^ n : Pos α) : α) = (a : α) ^ n := rfl

@[simp]
theorem mk_pow {x : α} (hx : 0 < x) (n : ℕ) :
    (⟨x, hx⟩ : Pos α) ^ n = ⟨x ^ n, pow_pos hx n⟩ :=
  rfl

variable [NeZero (1 : α)]

instance monoid : Monoid (Pos α) :=
  fast_instance% val_injective.monoid _ Pos.coe_one Pos.coe_mul Pos.coe_pow

end Pow

instance commMonoid [CommMonoidWithZero α] [PartialOrder α] [PosMulStrictMono α]
    [ZeroLEOneClass α] [NeZero (1 : α)] : CommMonoid (Pos α) :=
  fast_instance% val_injective.commMonoid _ Pos.coe_one Pos.coe_mul Pos.coe_pow

end Pos
