module

public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.RingTheory.Ideal.Maps

import Mathlib.Algebra.BigOperators.Fin

/-!
# Pointed Formal Sums over Commutative Monoids with Zero

This module constructs the commutative semiring `PointedFormalSum B` ($B^+$) of finite formal
sums of elements of a commutative monoid with zero `B`, in which `0 : B` is identified with the
empty formal sum `0 : PointedFormalSum B`:

1. **Carrier and semiring structure (`PointedFormalSum B`)**: finitely supported `ℕ`-valued
   multiplicity functions on `{x : B // x ≠ 0}`, equipped with pointwise addition and Cauchy
   convolution multiplication discarding zero products.
2. **Canonical embedding (`PointedFormalSum.of`)**: injective pointed multiplicative map
   `B →*₀ PointedFormalSum B` generating `PointedFormalSum B` additively, with induction
   principle `PointedFormalSum.induction_on` and homomorphism extensionality
   `PointedFormalSum.hom_ext`.
3. **Universal property and functoriality (`PointedFormalSum.lift`, `PointedFormalSum.map`)**:
   the canonical equivalence `(B →*₀ S) ≃ (PointedFormalSum B →+* S)` into any commutative
   semiring `S`, and pushforward `PointedFormalSum.map` along pointed monoid homomorphisms.
4. **Multiset and finite-sum bridge (`PointedFormalSum.toMultiset`)**: canonical nonzero-element
   multiset `s.toMultiset`, recovery `(s.toMultiset.map of).sum = s`, filter bridge
   `toMultiset_sum_map_of_eq_filter`, left-multiplication filter law `toMultiset_mul_left_of`, and
   finite `Fin r`-indexed representations `exists_fin_sum_of_nonzero` and `exists_fin_sum_of`.

## Main declarations

- `PointedFormalSum`, `PointedFormalSum.toFinsupp_injective`, `PointedFormalSum.instCommSemiring`:
  carrier and commutative semiring structure of $B^+$.
- `PointedFormalSum.of`, `PointedFormalSum.of_eq_zero_iff`, `PointedFormalSum.of_injective`,
  `PointedFormalSum.induction_on`, `PointedFormalSum.hom_ext`: canonical embedding and generation.
- `PointedFormalSum.lift`, `PointedFormalSum.map`, `PointedFormalSum.map_surjective`,
  `PointedFormalSum.map_injective`: universal property and functoriality.
- `PointedFormalSum.toMultiset`, `PointedFormalSum.sum_map_of_toMultiset`,
  `PointedFormalSum.toMultiset_sum_map_of_eq_filter`, `PointedFormalSum.toMultiset_mul_left_of`,
  `PointedFormalSum.toMultiset_map`, `PointedFormalSum.exists_fin_sum_of_nonzero`,
  `PointedFormalSum.exists_fin_sum_of`: multiset and finite-tuple correspondence.

## References

* Toshiro Hiranouchi, *Krasner Completions of Filtered Bands*, arXiv:2609.00820 (2026) (source
  licensed under CC BY 4.0).
-/

universe u v w

/-- The commutative semiring $B^+$ of finite formal sums of elements of a commutative monoid with
zero `B`, in which `0 : B` is identified with the empty formal sum `0 : PointedFormalSum B`. -/
@[ext]
public structure PointedFormalSum (B : Type u) [CommMonoidWithZero B] where
  /-- Underlying finitely supported multiplicity function on the nonzero elements of `B`. -/
  toFinsupp : {x : B // x ≠ 0} →₀ ℕ

namespace PointedFormalSum

section Carrier
variable {B : Type u} [CommMonoidWithZero B]

/-- `PointedFormalSum.toFinsupp` is injective. -/
public lemma toFinsupp_injective : Function.Injective (toFinsupp (B := B)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h

public instance instZero : Zero (PointedFormalSum B) := ⟨⟨0⟩⟩

public noncomputable instance instAdd : Add (PointedFormalSum B) :=
  ⟨fun s t ↦ ⟨s.toFinsupp + t.toFinsupp⟩⟩

public noncomputable instance instSMulNat : SMul ℕ (PointedFormalSum B) :=
  ⟨fun n s ↦ ⟨n • s.toFinsupp⟩⟩

public section

@[simp] lemma toFinsupp_zero : (0 : PointedFormalSum B).toFinsupp = 0 := by rfl

@[simp] lemma toFinsupp_add (s t : PointedFormalSum B) :
    (s + t).toFinsupp = s.toFinsupp + t.toFinsupp := by rfl

lemma toFinsupp_nsmul (n : ℕ) (s : PointedFormalSum B) :
    (n • s).toFinsupp = n • s.toFinsupp := by rfl

end

/-- Additive commutative monoid structure on `PointedFormalSum B`. -/
public noncomputable instance instAddCommMonoid : AddCommMonoid (PointedFormalSum B) :=
  toFinsupp_injective.addCommMonoid toFinsupp rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- When `B` is a subsingleton, `{x : B // x ≠ 0}` is empty and `PointedFormalSum B` is trivial. -/
public instance instSubsingleton [Subsingleton B] : Subsingleton (PointedFormalSum B) :=
  have : IsEmpty {x : B // x ≠ 0} := ⟨fun ⟨x, hx⟩ ↦ hx (Subsingleton.elim x 0)⟩
  ⟨fun s t ↦ PointedFormalSum.ext (Subsingleton.elim s.toFinsupp t.toFinsupp)⟩

private noncomputable def mono (a : B) (k : ℕ) : PointedFormalSum B :=
  @dite _ (a = 0) (Classical.propDecidable _) (fun _ ↦ 0) (fun h ↦ ⟨Finsupp.single ⟨a, h⟩ k⟩)

public noncomputable instance instOne : One (PointedFormalSum B) where
  one := @dite _ ((1 : B) = 0) (Classical.propDecidable _) (fun _ ↦ 0)
    (fun h ↦ ⟨Finsupp.single ⟨1, h⟩ 1⟩)

public noncomputable instance instMul : Mul (PointedFormalSum B) where
  mul s t := s.toFinsupp.sum fun a m ↦ t.toFinsupp.sum fun b n ↦
    @dite _ (a.val * b.val = 0) (Classical.propDecidable _) (fun _ ↦ 0)
      (fun h ↦ ⟨Finsupp.single ⟨a.val * b.val, h⟩ (m * n)⟩)

private lemma mul_eq_sum (s t : PointedFormalSum B) :
    s * t = s.toFinsupp.sum fun a m ↦ t.toFinsupp.sum fun b n ↦ mono (a.val * b.val) (m * n) := by
  rfl

private lemma one_eq_mono : (1 : PointedFormalSum B) = mono 1 1 := by rfl

private lemma mono_zero_left (k : ℕ) : mono (0 : B) k = 0 := by simp [mono]

private lemma mono_zero_right (a : B) : mono a 0 = 0 := by
  dsimp only [mono]
  split_ifs with h
  · rfl
  · ext x; simp

private lemma mono_of_ne_zero {a : B} (ha : a ≠ 0) (k : ℕ) :
    mono a k = ⟨Finsupp.single ⟨a, ha⟩ k⟩ := by simp [mono, ha]

private lemma mono_add (a : B) (k₁ k₂ : ℕ) : mono a (k₁ + k₂) = mono a k₁ + mono a k₂ := by
  dsimp only [mono]
  split_ifs with h
  · simp
  · ext x; simp [Finsupp.single_add]

private lemma zero_mul' (t : PointedFormalSum B) : 0 * t = 0 := by
  rw [mul_eq_sum, toFinsupp_zero, Finsupp.sum_zero_index]

private lemma mul_zero' (s : PointedFormalSum B) : s * 0 = 0 := by
  rw [mul_eq_sum, toFinsupp_zero]
  simp only [Finsupp.sum_zero_index]
  exact Finset.sum_const_zero

private lemma left_distrib' (r s t : PointedFormalSum B) : r * (s + t) = r * s + r * t := by
  rw [mul_eq_sum, mul_eq_sum, mul_eq_sum, toFinsupp_add]
  have hinner : ∀ (a : {x : B // x ≠ 0}) (m : ℕ),
      (s.toFinsupp + t.toFinsupp).sum (fun b n ↦ mono (a.val * b.val) (m * n)) =
        s.toFinsupp.sum (fun b n ↦ mono (a.val * b.val) (m * n)) +
          t.toFinsupp.sum (fun b n ↦ mono (a.val * b.val) (m * n)) := fun a m ↦
    Finsupp.sum_add_index' (fun b ↦ by rw [mul_zero, mono_zero_right])
      (fun b _ _ ↦ by rw [mul_add, mono_add])
  simp_rw [hinner]
  exact Finset.sum_add_distrib

private lemma right_distrib' (r s t : PointedFormalSum B) : (r + s) * t = r * t + s * t := by
  rw [mul_eq_sum, mul_eq_sum, mul_eq_sum, toFinsupp_add]
  refine Finsupp.sum_add_index' (fun a ↦ ?_) (fun a _ _ ↦ ?_)
  · simp only [zero_mul, mono_zero_right]; exact Finset.sum_const_zero
  · simp only [add_mul, mono_add, Finsupp.sum]; exact Finset.sum_add_distrib

private lemma mul_comm' (s t : PointedFormalSum B) : s * t = t * s := by
  rw [mul_eq_sum, mul_eq_sum, Finsupp.sum_comm]
  refine Finsupp.sum_congr fun b _ ↦ Finsupp.sum_congr fun a _ ↦ ?_
  rw [mul_comm a.val b.val, mul_comm _ (t.toFinsupp b)]

private lemma mono_mul_mono (a b : B) (m n : ℕ) : mono a m * mono b n = mono (a * b) (m * n) := by
  by_cases ha : a = 0
  · subst ha; rw [mono_zero_left, zero_mul', zero_mul, mono_zero_left]
  by_cases hb : b = 0
  · subst hb; rw [mono_zero_left, mul_zero', mul_zero, mono_zero_left]
  rw [mono_of_ne_zero ha, mono_of_ne_zero hb, mul_eq_sum,
    Finsupp.sum_single_index (by simp [mono_zero_right])]
  exact Finsupp.sum_single_index (by rw [mul_zero, mono_zero_right])

private lemma finsInd {motive : PointedFormalSum B → Prop} (s : PointedFormalSum B)
    (h0 : motive 0) (hmono : ∀ (a : B) (k : ℕ), a ≠ 0 → motive (mono a k))
    (hadd : ∀ x y, motive x → motive y → motive (x + y)) : motive s := by
  obtain ⟨f⟩ := s
  induction f using Finsupp.induction with
  | zero => exact h0
  | single_add x k g _ _ hg =>
      exact hadd ⟨Finsupp.single x k⟩ ⟨g⟩
        ((mono_of_ne_zero x.property k).symm ▸ hmono x.val k x.property) hg

private lemma one_mul' (s : PointedFormalSum B) : 1 * s = s := by
  induction s using finsInd with
  | h0 => exact mul_zero' 1
  | hmono a k _ => rw [one_eq_mono, mono_mul_mono, one_mul, one_mul]
  | hadd x y hx hy => rw [left_distrib', hx, hy]

private lemma mul_assoc' (r s t : PointedFormalSum B) : r * s * t = r * (s * t) := by
  induction r using finsInd with
  | h0 => rw [zero_mul', zero_mul', zero_mul']
  | hadd x y hx hy => rw [right_distrib', right_distrib', hx, hy, right_distrib']
  | hmono a k _ =>
    induction s using finsInd with
    | h0 => rw [mul_zero', zero_mul', mul_zero']
    | hadd x y hx hy => rw [left_distrib', right_distrib', hx, hy, right_distrib', left_distrib']
    | hmono b m _ =>
      induction t using finsInd with
      | h0 => rw [mul_zero', mul_zero', mul_zero']
      | hadd x y hx hy => rw [left_distrib', left_distrib', left_distrib', hx, hy]
      | hmono c n _ => simp only [mono_mul_mono, mul_assoc]

/-- Commutative semiring structure on `PointedFormalSum B`. -/
public noncomputable instance instCommSemiring :
    CommSemiring (PointedFormalSum B) :=
  { instAddCommMonoid with
    one := 1
    mul := (· * ·)
    zero_mul := fun t ↦ by exact zero_mul' t
    mul_zero := fun s ↦ by exact mul_zero' s
    left_distrib := fun r s t ↦ by exact left_distrib' r s t
    right_distrib := fun r s t ↦ by exact right_distrib' r s t
    one_mul := fun s ↦ by exact one_mul' s
    mul_one := fun s ↦ by rw [mul_comm', one_mul']
    mul_assoc := fun r s t ↦ by exact mul_assoc' r s t
    mul_comm := fun s t ↦ by exact mul_comm' s t }

public section

/-- Canonical pointed multiplicative embedding `B →*₀ PointedFormalSum B` sending `0 ↦ 0` and
each nonzero element `a : B` to its formal singleton `⟨Finsupp.single ⟨a, ha⟩ 1⟩`. -/
noncomputable def of : B →*₀ PointedFormalSum B where
  toFun a := @dite _ (a = 0) (Classical.propDecidable _) (fun _ ↦ 0)
    (fun h ↦ ⟨Finsupp.single ⟨a, h⟩ 1⟩)
  map_zero' := by exact mono_zero_left 1
  map_one' := by rfl
  map_mul' a b := by exact (mono_mul_mono a b 1 1).symm

/-- Explicit value of `PointedFormalSum.of a` on a nonzero element `a ≠ 0`. -/
lemma of_apply_of_ne_zero {a : B} (ha : a ≠ 0) :
    of a = ⟨Finsupp.single ⟨a, ha⟩ 1⟩ := by
  exact mono_of_ne_zero ha 1

@[simp] lemma toFinsupp_of_of_ne_zero {a : B} (ha : a ≠ 0) :
    (of a).toFinsupp = Finsupp.single ⟨a, ha⟩ 1 := by rw [of_apply_of_ne_zero ha]

@[grind =] lemma of_zero : of (0 : B) = 0 := map_zero of

@[grind =] lemma of_one : of (1 : B) = 1 := map_one of

@[simp, grind =] lemma of_mul (a b : B) : of (a * b) = of a * of b := map_mul of a b

@[simp, grind =] lemma of_pow (a : B) (n : ℕ) : of (a ^ n) = of a ^ n := map_pow of a n

/-- A singleton formal sum `of a` vanishes if and only if `a = 0`. -/
@[simp, grind =] lemma of_eq_zero_iff {a : B} : of a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  by_contra ha
  have hfs : (of a).toFinsupp = 0 := by rw [h, toFinsupp_zero]
  rw [toFinsupp_of_of_ne_zero ha] at hfs
  exact Finsupp.single_ne_zero.mpr one_ne_zero hfs

lemma of_ne_zero_iff {a : B} : of a ≠ 0 ↔ a ≠ 0 := of_eq_zero_iff.not

/-- The canonical map `PointedFormalSum.of : B →*₀ PointedFormalSum B` is injective. -/
lemma of_injective : Function.Injective (of (B := B)) := by
  intro a b hab
  by_cases ha : a = 0
  · subst ha; rw [map_zero] at hab; exact (of_eq_zero_iff.mp hab.symm).symm
  · have hb : b ≠ 0 := of_ne_zero_iff.mp (hab ▸ of_ne_zero_iff.mpr ha)
    have hfs : Finsupp.single (⟨a, ha⟩ : {x : B // x ≠ 0}) 1 = Finsupp.single ⟨b, hb⟩ 1 := by
      rw [← toFinsupp_of_of_ne_zero ha, hab, toFinsupp_of_of_ne_zero hb]
    exact congrArg Subtype.val (Finsupp.single_left_injective one_ne_zero hfs)

@[simp, grind =] lemma of_inj {a b : B} : of a = of b ↔ a = b := of_injective.eq_iff

end

/-- When `B` is nontrivial, `PointedFormalSum B` is nontrivial. -/
public instance instNontrivial [Nontrivial B] : Nontrivial (PointedFormalSum B) :=
  of_injective.nontrivial

private lemma mono_eq_nsmul_of (a : B) (k : ℕ) : mono a k = k • of a := by
  by_cases ha : a = 0
  · subst ha; rw [mono_zero_left, map_zero, smul_zero]
  · rw [mono_of_ne_zero ha]
    ext x
    rw [toFinsupp_nsmul, toFinsupp_of_of_ne_zero ha, Finsupp.smul_single', mul_one]

public section

/-- Linear induction principle for `PointedFormalSum B` generated by `0`, `of a` for `a ≠ 0`, and
addition. -/
@[elab_as_elim]
lemma induction_on {motive : PointedFormalSum B → Prop} (s : PointedFormalSum B)
    (zero : motive 0) (of_ne : ∀ a : B, a ≠ 0 → motive (of a))
    (add : ∀ s t : PointedFormalSum B, motive s → motive t → motive (s + t)) :
    motive s := by
  induction s using finsInd with
  | h0 => exact zero
  | hadd x y hx hy => exact add x y hx hy
  | hmono a k ha =>
      rw [mono_eq_nsmul_of]
      induction k with
      | zero => simpa using zero
      | succ n hn => rw [succ_nsmul]; exact add _ _ hn (of_ne a ha)

/-- Two semiring homomorphisms out of `PointedFormalSum B` are equal iff they agree on `of a` for
all `a : B`. -/
lemma hom_ext {S : Type v} [CommSemiring S] {g₁ g₂ : PointedFormalSum B →+* S}
    (h : ∀ a : B, g₁ (of a) = g₂ (of a)) : g₁ = g₂ := by
  ext s
  induction s using induction_on with
  | zero => simp
  | of_ne a _ => exact h a
  | add s t hs ht => simp [hs, ht]

end

private lemma liftSum_mono {S : Type v} [CommSemiring S] (f : B →*₀ S) (a : B) (k : ℕ) :
    (mono a k).toFinsupp.sum (fun x n ↦ n • f x.val) = k • f a := by
  by_cases ha : a = 0
  · subst ha; simp [mono_zero_left]
  · rw [mono_of_ne_zero ha]
    dsimp only
    exact Finsupp.sum_single_index (zero_nsmul _)

public section

/-- Universal property of `PointedFormalSum B`: pointed multiplicative maps `B →*₀ S` into a
commutative semiring `S` correspond bijectively to semiring homomorphisms
`PointedFormalSum B →+* S`. -/
noncomputable def lift {S : Type v} [CommSemiring S] :
    (B →*₀ S) ≃ (PointedFormalSum B →+* S) where
  toFun f :=
    { toFun s := s.toFinsupp.sum fun x n ↦ n • f x.val
      map_zero' := Finsupp.sum_zero_index
      map_one' := by rw [one_eq_mono, liftSum_mono, one_smul, map_one]
      map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ zero_nsmul _) (fun _ ↦ add_nsmul _)
      map_mul' s t := by
        let F : PointedFormalSum B →+ S :=
          { toFun u := u.toFinsupp.sum fun x n ↦ n • f x.val
            map_zero' := Finsupp.sum_zero_index
            map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ zero_nsmul _) (fun _ ↦ add_nsmul _) }
        change F (s * t) = F s * F t
        induction s using finsInd with
        | h0 => simp
        | hadd x y hx hy => simp [add_mul, hx, hy]
        | hmono a k _ =>
          induction t using finsInd with
          | h0 => simp
          | hadd x y hx hy => simp [mul_add, hx, hy]
          | hmono b m _ =>
              change (mono a k * mono b m).toFinsupp.sum (fun x n ↦ n • f x.val) =
                ((mono a k).toFinsupp.sum (fun x n ↦ n • f x.val)) *
                  ((mono b m).toFinsupp.sum (fun x n ↦ n • f x.val))
              rw [mono_mul_mono, liftSum_mono, liftSum_mono, liftSum_mono, map_mul]
              simp only [nsmul_eq_mul, Nat.cast_mul, mul_assoc, mul_left_comm] }
  invFun g := (g : PointedFormalSum B →*₀ S).comp of
  left_inv f := by
    ext a
    change (mono a 1).toFinsupp.sum (fun x n ↦ n • f x.val) = f a
    rw [liftSum_mono, one_smul]
  right_inv g := hom_ext fun a ↦ by
    change (mono a 1).toFinsupp.sum (fun x n ↦ n • g (of x.val)) = g (of a)
    by_cases ha : a = 0
    · subst ha; simp [mono_zero_left]
    · rw [mono_of_ne_zero ha]
      dsimp only
      rw [Finsupp.sum_single_index (zero_nsmul (g (of a))), one_smul]

/-- Explicit summation formula for `PointedFormalSum.lift`. -/
lemma lift_apply {S : Type v} [CommSemiring S] (f : B →*₀ S) (s : PointedFormalSum B) :
    lift f s = s.toFinsupp.sum fun x n ↦ n • f x.val := by rfl

@[simp, grind =] lemma lift_of {S : Type v} [CommSemiring S] (f : B →*₀ S) (a : B) :
    lift f (of a) = f a := DFunLike.congr_fun (lift.left_inv f) a

@[simp, grind =] lemma lift_symm_apply {S : Type v} [CommSemiring S]
    (g : PointedFormalSum B →+* S) (a : B) : lift.symm g a = g (of a) := by rfl

/-- Explicit formula for `PointedFormalSum.lift.symm` as precomposition with `of`. -/
lemma lift_symm_eq {S : Type v} [CommSemiring S] (g : PointedFormalSum B →+* S) :
    lift.symm g = (g : PointedFormalSum B →*₀ S).comp of := by rfl

/-! ### Functoriality -/

/-- Functorial semiring homomorphism `PointedFormalSum B →+* PointedFormalSum C` induced by a
pointed multiplicative morphism `f : B →*₀ C`. -/
noncomputable def map {C : Type v} [CommMonoidWithZero C] (f : B →*₀ C) :
    PointedFormalSum B →+* PointedFormalSum C := lift ((of (B := C)).comp f)

lemma map_def {C : Type v} [CommMonoidWithZero C] (f : B →*₀ C) :
    map f = lift ((of (B := C)).comp f) := by rfl

@[simp, grind =] lemma map_of {C : Type v} [CommMonoidWithZero C] (f : B →*₀ C) (a : B) :
    map f (of a) = of (f a) := by simp [map_def]

@[simp] lemma map_id : map (MonoidWithZeroHom.id B) = RingHom.id (PointedFormalSum B) :=
  hom_ext fun a ↦ by simp

lemma map_id_apply (s : PointedFormalSum B) : map (MonoidWithZeroHom.id B) s = s := by
  rw [map_id, RingHom.id_apply]

/-- Composition law for `PointedFormalSum.map`. -/
lemma map_comp {C : Type v} {D : Type w} [CommMonoidWithZero C] [CommMonoidWithZero D]
    (g : C →*₀ D) (f : B →*₀ C) : map (g.comp f) = (map g).comp (map f) :=
  hom_ext fun a ↦ by simp

lemma map_comp_apply {C : Type v} {D : Type w} [CommMonoidWithZero C] [CommMonoidWithZero D]
    (g : C →*₀ D) (f : B →*₀ C) (s : PointedFormalSum B) :
    map g (map f s) = map (g.comp f) s := by rw [map_comp, RingHom.comp_apply]

/-- Surjectivity of `f : B →*₀ C` implies surjectivity of `PointedFormalSum.map f`. -/
lemma map_surjective {C : Type v} [CommMonoidWithZero C] {f : B →*₀ C}
    (hf : Function.Surjective f) : Function.Surjective (map f) := by
  intro t
  induction t using induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of_ne c _ => obtain ⟨b, rfl⟩ := hf c; exact ⟨of b, map_of f b⟩
  | add t₁ t₂ ht₁ ht₂ =>
      obtain ⟨s₁, rfl⟩ := ht₁
      obtain ⟨s₂, rfl⟩ := ht₂
      exact ⟨s₁ + s₂, map_add _ s₁ s₂⟩

/-! ### Multiset and Finite-Sum Bridge -/

/-- Canonical multiset of nonzero elements of `B` (counted with multiplicity) representing a
pointed formal sum `s : PointedFormalSum B`. -/
def toMultiset (s : PointedFormalSum B) : Multiset B :=
  s.toFinsupp.toMultiset.map Subtype.val

lemma toMultiset_def (s : PointedFormalSum B) :
    s.toMultiset = s.toFinsupp.toMultiset.map Subtype.val := by rfl

@[simp] lemma toMultiset_zero : (0 : PointedFormalSum B).toMultiset = 0 := by simp [toMultiset_def]

@[simp] lemma toMultiset_add (s t : PointedFormalSum B) :
    (s + t).toMultiset = s.toMultiset + t.toMultiset := by
  rw [toMultiset_def, toFinsupp_add, map_add, Multiset.map_add, ← toMultiset_def, ← toMultiset_def]

@[simp] lemma toMultiset_of_of_ne_zero {a : B} (ha : a ≠ 0) : (of a).toMultiset = {a} := by
  simp [toMultiset_def, ha]

/-- Every element occurring in `s.toMultiset` is nonzero in `B`. -/
lemma ne_zero_of_mem_toMultiset {s : PointedFormalSum B} {a : B} (ha : a ∈ s.toMultiset) :
    a ≠ 0 := by
  rcases Multiset.mem_map.mp ha with ⟨⟨x, hx⟩, _, rfl⟩
  exact hx

/-- Summing `PointedFormalSum.of` over `s.toMultiset` recovers `s`. -/
@[simp, grind =] lemma sum_map_of_toMultiset (s : PointedFormalSum B) :
    (s.toMultiset.map of).sum = s := by
  induction s using induction_on with
  | zero => simp
  | of_ne a ha => simp [toMultiset_of_of_ne_zero ha]
  | add s t hs ht => simp [hs, ht]

/-- Any multiset of nonzero elements of `B` whose formal sum equals `s` coincides with
`s.toMultiset`. -/
lemma multiset_eq_toMultiset_of_sum_eq {m : Multiset B} {s : PointedFormalSum B}
    (hm : ∀ a ∈ m, a ≠ 0) (hs : (m.map of).sum = s) : m = s.toMultiset := by
  subst hs
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m' ih =>
      have ha : a ≠ 0 := hm a (Multiset.mem_cons_self a m')
      have hm' : ∀ x ∈ m', x ≠ 0 := fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.map_cons, Multiset.sum_cons, toMultiset_add, toMultiset_of_of_ne_zero ha,
        ← ih hm', Multiset.singleton_add]

@[simp] lemma toMultiset_sum_map_of {m : Multiset B} (hm : ∀ a ∈ m, a ≠ 0) :
    (m.map of).sum.toMultiset = m := (multiset_eq_toMultiset_of_sum_eq hm rfl).symm

/-- Two multisets of nonzero elements of `B` define the same pointed formal sum if and only if they
are equal as multisets. -/
lemma multiset_map_of_sum_eq_iff {m₁ m₂ : Multiset B}
    (hm₁ : ∀ a ∈ m₁, a ≠ 0) (hm₂ : ∀ a ∈ m₂, a ≠ 0) :
    (m₁.map of).sum = (m₂.map of).sum ↔ m₁ = m₂ :=
  ⟨fun h ↦ by rw [multiset_eq_toMultiset_of_sum_eq hm₁ h, toMultiset_sum_map_of hm₂],
    fun h ↦ by rw [h]⟩

/-- For any multiset `m : Multiset B`, `toMultiset` of `(m.map of).sum` is the filter of nonzero
entries of `m`. -/
@[simp] lemma toMultiset_sum_map_of_eq_filter (m : Multiset B)
    [DecidablePred (· ≠ (0 : B))] :
    (m.map of).sum.toMultiset = m.filter (· ≠ 0) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m' ih =>
      by_cases ha : a = 0
      · subst ha
        simp [ih]
      · simp [ha, ih, Multiset.singleton_add]

/-- Left multiplication by `of a` acts on `toMultiset` by mapping `(a * ·)` and filtering out
zeros. -/
lemma toMultiset_mul_left_of (a : B) (s : PointedFormalSum B) [DecidablePred (· ≠ (0 : B))] :
    (of a * s).toMultiset = (s.toMultiset.map (a * ·)).filter (· ≠ 0) := by
  induction s using induction_on with
  | zero => simp
  | of_ne b hb =>
      rw [← of_mul, toMultiset_of_of_ne_zero hb, Multiset.map_singleton, Multiset.filter_singleton]
      by_cases hab : a * b = 0
      · simp [hab]
      · rw [toMultiset_of_of_ne_zero hab]; simp [hab]
  | add s t hs ht =>
      simp only [mul_add, toMultiset_add, Multiset.map_add, Multiset.filter_add, hs, ht]

/-- `toMultiset` of `PointedFormalSum.map f s` maps `f` over `s.toMultiset` and filters out
zeros. -/
lemma toMultiset_map {C : Type v} [CommMonoidWithZero C] (f : B →*₀ C) (s : PointedFormalSum B)
    [DecidablePred (· ≠ (0 : C))] :
    (map f s).toMultiset = (s.toMultiset.map f).filter (· ≠ 0) := by
  have hcomp : (of (B := C) ∘ f) = (map f ∘ of) := funext fun a ↦ (map_of f a).symm
  have hsum : ((s.toMultiset.map f).map of).sum = map f s := by
    rw [Multiset.map_map, hcomp, ← Multiset.map_map, ← map_multiset_sum, sum_map_of_toMultiset]
  rw [← hsum, toMultiset_sum_map_of_eq_filter]

/-- Injectivity of `f : B →*₀ C` implies injectivity of `PointedFormalSum.map f`. -/
lemma map_injective {C : Type v} [CommMonoidWithZero C] {f : B →*₀ C}
    (hf : Function.Injective f) : Function.Injective (map f) := by
  intro s₁ s₂ h
  have hne : ∀ s : PointedFormalSum B, ∀ c ∈ s.toMultiset.map f, c ≠ 0 := by
    intro s c hc
    rcases Multiset.mem_map.mp hc with ⟨b, hb, rfl⟩
    exact fun hfb ↦ ne_zero_of_mem_toMultiset hb (hf (hfb.trans (map_zero f).symm))
  have hcomp : ((of (B := C)) ∘ f) = (map f ∘ of) := funext fun a ↦ (map_of f a).symm
  have hsum : ∀ s : PointedFormalSum B, ((s.toMultiset.map f).map of).sum = map f s := fun s ↦ by
    rw [Multiset.map_map, hcomp, ← Multiset.map_map, ← map_multiset_sum, sum_map_of_toMultiset]
  have hm : s₁.toMultiset.map f = s₂.toMultiset.map f :=
    (multiset_map_of_sum_eq_iff (hne s₁) (hne s₂)).mp (by rw [hsum, hsum, h])
  rw [← sum_map_of_toMultiset s₁, ← sum_map_of_toMultiset s₂, Multiset.map_injective hf hm]

end

private lemma exists_fin_sum_of_list :
    ∀ (l : List B), (∀ x ∈ l, x ≠ 0) →
      ∃ (r : ℕ) (a : Fin r → B), (∀ i, a i ≠ 0) ∧ ∑ i, of (a i) = ((l : Multiset B).map of).sum
  | [], _ => ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | x :: xs, hl => by
      have hx : x ≠ 0 := hl x List.mem_cons_self
      have hxs : ∀ y ∈ xs, y ≠ 0 := fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
      obtain ⟨r, a, ha, hsum⟩ := exists_fin_sum_of_list xs hxs
      refine ⟨r + 1, Fin.cons x a, Fin.forall_fin_succ.mpr ⟨hx, ha⟩, ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp_rw [Fin.cons_succ]
      rw [hsum, ← Multiset.cons_coe, Multiset.map_cons, Multiset.sum_cons]

public section

/-- Every pointed formal sum `s : PointedFormalSum B` can be written as a finite sum
`∑ i : Fin r, of (a i)` of nonzero elements `a i ≠ 0` (with `r = 0` when `s = 0`). -/
lemma exists_fin_sum_of_nonzero (s : PointedFormalSum B) :
    ∃ (r : ℕ) (a : Fin r → B), (∀ i, a i ≠ 0) ∧ ∑ i, of (a i) = s := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep s.toMultiset
  have hlm : (l : Multiset B) = s.toMultiset := hl
  have hne : ∀ x ∈ l, x ≠ 0 := fun x hx ↦
    ne_zero_of_mem_toMultiset (hlm ▸ Multiset.mem_coe.mpr hx)
  obtain ⟨r, a, ha, hsum⟩ := exists_fin_sum_of_list l hne
  exact ⟨r, a, ha, by rw [hsum, hlm, sum_map_of_toMultiset]⟩

/-- Every pointed formal sum `s : PointedFormalSum B` can be written as a nonempty finite sum
`∑ i : Fin r, of (a i)` with `1 ≤ r` (using `r = 1` and `a = fun _ ↦ 0` when `s = 0`). -/
lemma exists_fin_sum_of (s : PointedFormalSum B) :
    ∃ (r : ℕ) (_ : 1 ≤ r) (a : Fin r → B), ∑ i, of (a i) = s := by
  obtain ⟨r, a, _, ha⟩ := exists_fin_sum_of_nonzero s
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨1, le_rfl, fun _ ↦ 0, by simp [← ha]⟩
  · exact ⟨r, hr, a, ha⟩

end

end Carrier

end PointedFormalSum
