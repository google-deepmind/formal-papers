/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.NonAssociative.Leibniz.CentralSeries
public import Mathlib.Order.Zorn
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Series, Solvability, Nilpotency, Hypercentrality, and Prime Ideals of Left Leibniz Algebras

This module develops subalgebra and ideal spans, ideal brackets, finite and transfinite derived
series, solvability, the solvable radical, nilpotency and local nilpotency (bridged to
`upperCentralSeries` and `lowerCentralSeries`), hypercentrality (including the theorem that every
hypercentral left Leibniz algebra is locally nilpotent), simplicity, semisimplicity, and prime and
semiprime ideals with the prime radical.

## Main declarations

- `LeftLeibnizSubalgebra.subalgebraSpan`: smallest left Leibniz subalgebra containing a set.
- `LeftLeibnizIdeal.idealBracket`, `LeftLeibnizIdeal.sup_inf_assoc_of_le`: product of two-sided
  ideals `[I, J]` and lattice modularity.
- `LeftLeibnizAlgebra.derivedSeries`, `LeftLeibnizAlgebra.transfiniteDerivedSeries`,
  `LeftLeibnizAlgebra.IsAbelian`, `LeftLeibnizAlgebra.IsSolvable`,
  `LeftLeibnizAlgebra.solvableRadical`: derived series, solvability, and the solvable radical.
- `LeftLeibnizAlgebra.IsNilpotent`, `LeftLeibnizAlgebra.IsLocallyNilpotent`,
  `LeftLeibnizAlgebra.hypercenter`, `LeftLeibnizAlgebra.IsHypercentral`,
  `LeftLeibnizAlgebra.IsHypercentral.isLocallyNilpotent`: nilpotency, local nilpotency, and
  hypercentrality.
- `LeftLeibnizAlgebra.IsSimple`, `LeftLeibnizAlgebra.IsSemisimple`,
  `LeftLeibnizIdeal.IsPrime`, `LeftLeibnizIdeal.IsSemiprime`,
  `LeftLeibnizIdeal.IsMinimalPrimeOver`, `LeftLeibnizIdeal.exists_minimalPrimeOver_le`,
  `LeftLeibnizAlgebra.primeRadicalOver`, `LeftLeibnizAlgebra.primeRadical`: simplicity,
  semisimplicity, prime/semiprime ideals, and the prime radical.

## References

* Calvin Tcheka, Guy R. Biyogmam, Bell Bogmis N. G, Batkam Mbatchou V. Jacky III, *Descending
  Chain Conditions on Leibniz Algebras*, arXiv:2605.29865 (2026) (source licensed under CC0
  1.0).
-/

universe u v w

public section

namespace LeftLeibnizSubalgebra

section Span

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- The smallest left Leibniz subalgebra of `L` containing a subset `s`. -/
def subalgebraSpan (s : Set L) : LeftLeibnizSubalgebra R L :=
  sInf {H : LeftLeibnizSubalgebra R L | s ⊆ H}

/-- Definitional characterization of `subalgebraSpan`. -/
theorem subalgebraSpan_def (s : Set L) :
    subalgebraSpan R L s = sInf {H : LeftLeibnizSubalgebra R L | s ⊆ H} := by
  unfold subalgebraSpan; rfl

variable {R L}

/-- Every element of `s` belongs to `subalgebraSpan R L s`. -/
theorem subset_subalgebraSpan {s : Set L} : s ⊆ subalgebraSpan R L s := fun _ hx ↦ by
  rw [subalgebraSpan_def, SetLike.mem_coe, ← mem_toSubmodule, sInf_toSubmodule, Submodule.mem_sInf]
  rintro _ ⟨H, hH, rfl⟩
  exact hH hx

/-- `subalgebraSpan R L s` is contained in any left Leibniz subalgebra containing `s`. -/
theorem subalgebraSpan_le {s : Set L} {H : LeftLeibnizSubalgebra R L} (h : s ⊆ H) :
    subalgebraSpan R L s ≤ H :=
  sInf_le h

/-- Induction principle for elements of `subalgebraSpan R L s`. -/
@[elab_as_elim]
theorem subalgebraSpan_induction {s : Set L} {p : (x : L) → x ∈ subalgebraSpan R L s → Prop}
    (mem : ∀ x (hx : x ∈ s), p x (subset_subalgebraSpan hx))
    (zero : p 0 (zero_mem _))
    (add : ∀ x y hx hy, p x hx → p y hy → p (x + y) (add_mem hx hy))
    (smul : ∀ (r : R) x hx, p x hx → p (r • x) (SMulMemClass.smul_mem r hx))
    (lie : ∀ x y hx hy, p x hx → p y hy → p ⁅x, y⁆ (lie_mem _ hx hy))
    {x : L} (hx : x ∈ subalgebraSpan R L s) : p x hx := by
  let K : LeftLeibnizSubalgebra R L :=
    { carrier := {y | ∃ hy : y ∈ subalgebraSpan R L s, p y hy}
      zero_mem' := ⟨zero_mem _, zero⟩
      add_mem' := fun ⟨hx₁, hpx⟩ ⟨hy₁, hpy⟩ ↦ ⟨add_mem hx₁ hy₁, add _ _ hx₁ hy₁ hpx hpy⟩
      smul_mem' := fun r _ ⟨hx₁, hpx⟩ ↦ ⟨SMulMemClass.smul_mem r hx₁, smul r _ hx₁ hpx⟩
      lie_mem' := fun ⟨hx₁, hpx⟩ ⟨hy₁, hpy⟩ ↦ ⟨lie_mem _ hx₁ hy₁, lie _ _ hx₁ hy₁ hpx hpy⟩ }
  have hle : subalgebraSpan R L s ≤ K :=
    subalgebraSpan_le fun y hy ↦ ⟨subset_subalgebraSpan hy, mem y hy⟩
  exact (le_def.mp hle hx).2

end Span

end LeftLeibnizSubalgebra

namespace LeftLeibnizIdeal

section LatticeAndBracket

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

@[simp] theorem mem_sInf {S : Set (LeftLeibnizIdeal R L)} {x : L} :
    x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := by
  simp only [← mem_toSubmodule, sInf_toSubmodule, Submodule.mem_sInf, Set.forall_mem_image]

@[simp] theorem mem_iInf {ι : Sort*} {p : ι → LeftLeibnizIdeal R L} {x : L} :
    x ∈ ⨅ i, p i ↔ ∀ i, x ∈ p i := by
  rw [iInf, mem_sInf, Set.forall_mem_range]

/-- Membership in a directed supremum of left Leibniz ideals reduces to one term. -/
theorem mem_iSup_of_directed {ι : Sort*} [Nonempty ι] {p : ι → LeftLeibnizIdeal R L}
    (hdir : Directed (· ≤ ·) p) {x : L} :
    x ∈ ⨆ i, p i ↔ ∃ i, x ∈ p i := by
  rw [← mem_toSubmodule, iSup_toSubmodule]
  have hdir' : Directed (· ≤ ·) fun i ↦ (p i).toSubmodule := fun i j ↦
    (hdir i j).imp fun _ ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩
  exact Submodule.mem_iSup_of_directed (fun i ↦ (p i).toSubmodule) hdir'

/-- Modular law on the lattice of two-sided ideals of a left Leibniz algebra. -/
theorem sup_inf_assoc_of_le (I : LeftLeibnizIdeal R L) {J K : LeftLeibnizIdeal R L} (h : J ≤ K) :
    (I ⊔ J) ⊓ K = J ⊔ (I ⊓ K) := by
  apply toSubmodule_injective
  rw [inf_toSubmodule, sup_toSubmodule, sup_toSubmodule, inf_toSubmodule, sup_comm]
  exact _root_.sup_inf_assoc_of_le I.toSubmodule (show J.toSubmodule ≤ K.toSubmodule from h)

/-- Definitional characterization of `idealSpan`. -/
theorem idealSpan_def (s : Set L) :
    idealSpan R L s = sInf {I : LeftLeibnizIdeal R L | s ⊆ I} := rfl

/-- Induction principle for elements of `idealSpan R L s`. -/
@[elab_as_elim]
theorem idealSpan_induction {s : Set L} {p : (x : L) → x ∈ idealSpan R L s → Prop}
    (mem : ∀ x (hx : x ∈ s), p x (subset_idealSpan hx))
    (zero : p 0 (zero_mem _))
    (add : ∀ x y hx hy, p x hx → p y hy → p (x + y) (add_mem hx hy))
    (smul : ∀ (r : R) x hx, p x hx → p (r • x) (SMulMemClass.smul_mem r hx))
    (lie_left : ∀ x y hx, p x hx → p ⁅x, y⁆ (lie_mem_left _ hx))
    (lie_right : ∀ x y hy, p y hy → p ⁅x, y⁆ (lie_mem_right _ hy))
    {x : L} (hx : x ∈ idealSpan R L s) : p x hx := by
  let I : LeftLeibnizIdeal R L :=
    { carrier := {y | ∃ hy : y ∈ idealSpan R L s, p y hy}
      zero_mem' := ⟨zero_mem _, zero⟩
      add_mem' := fun ⟨hx₁, hpx⟩ ⟨hy₁, hpy⟩ ↦ ⟨add_mem hx₁ hy₁, add _ _ hx₁ hy₁ hpx hpy⟩
      smul_mem' := fun r _ ⟨hx₁, hpx⟩ ↦ ⟨SMulMemClass.smul_mem r hx₁, smul r _ hx₁ hpx⟩
      lie_mem_left' := fun {a y} ⟨hx₁, hpx⟩ ↦ ⟨lie_mem_left _ hx₁, lie_left a y hx₁ hpx⟩
      lie_mem_right' := fun {a y} ⟨hy₁, hpy⟩ ↦ ⟨lie_mem_right _ hy₁, lie_right a y hy₁ hpy⟩ }
  have hle : idealSpan R L s ≤ I := idealSpan_le.mpr fun y hy ↦ ⟨subset_idealSpan hy, mem y hy⟩
  exact (le_def.mp hle hx).2

/-- The product ideal `[I, J]` of two two-sided ideals `I, J : LeftLeibnizIdeal R L`, defined as
the two-sided ideal generated by all brackets `⁅x, y⁆` with `x ∈ I` and `y ∈ J`. -/
def idealBracket (I J : LeftLeibnizIdeal R L) : LeftLeibnizIdeal R L :=
  idealSpan R L {z : L | ∃ x ∈ I, ∃ y ∈ J, ⁅x, y⁆ = z}

/-- Definitional characterization of `idealBracket`. -/
theorem idealBracket_def (I J : LeftLeibnizIdeal R L) :
    idealBracket I J = idealSpan R L {z : L | ∃ x ∈ I, ∃ y ∈ J, ⁅x, y⁆ = z} := by
  unfold idealBracket; rfl

/-- Every bracket `⁅x, y⁆` with `x ∈ I` and `y ∈ J` lies in `idealBracket I J`. -/
theorem lie_mem_idealBracket {I J : LeftLeibnizIdeal R L} {x y : L} (hx : x ∈ I) (hy : y ∈ J) :
    ⁅x, y⁆ ∈ idealBracket I J :=
  subset_idealSpan ⟨x, hx, y, hy, rfl⟩

/-- `idealBracket I J` is contained in `I`. -/
theorem idealBracket_le_left (I J : LeftLeibnizIdeal R L) : idealBracket I J ≤ I :=
  idealSpan_le.mpr fun _ ⟨_, hx, _, _, h⟩ ↦ h ▸ I.lie_mem_left hx

/-- `idealBracket I J` is contained in `J`. -/
theorem idealBracket_le_right (I J : LeftLeibnizIdeal R L) : idealBracket I J ≤ J :=
  idealSpan_le.mpr fun _ ⟨_, _, _, hy, h⟩ ↦ h ▸ J.lie_mem_right hy

/-- Monotonicity of `idealBracket` in both arguments. -/
theorem idealBracket_mono {I I' J J' : LeftLeibnizIdeal R L} (hI : I ≤ I') (hJ : J ≤ J') :
    idealBracket I J ≤ idealBracket I' J' :=
  idealSpan_le.mpr fun _ ⟨_, hx, _, hy, h⟩ ↦ h ▸ lie_mem_idealBracket (hI hx) (hJ hy)

@[simp] theorem bot_idealBracket (J : LeftLeibnizIdeal R L) : idealBracket ⊥ J = ⊥ :=
  le_bot_iff.mp (idealBracket_le_left ⊥ J)

@[simp] theorem idealBracket_bot (I : LeftLeibnizIdeal R L) : idealBracket I ⊥ = ⊥ :=
  le_bot_iff.mp (idealBracket_le_right I ⊥)

/-- For a two-sided ideal `I`, `(idealBracket I I).toSubmodule` equals
`bracketSubmodule R L I.toSubmodule I.toSubmodule` because the linear span of
`{⁅x, y⁆ | x ∈ I, y ∈ I}` is already a two-sided ideal. -/
theorem idealBracket_self_toSubmodule (I : LeftLeibnizIdeal R L) :
    (idealBracket I I).toSubmodule =
      LeftLeibnizAlgebra.bracketSubmodule R L I.toSubmodule I.toSubmodule := by
  apply le_antisymm
  · let M := LeftLeibnizAlgebra.bracketSubmodule R L I.toSubmodule I.toSubmodule
    let K : LeftLeibnizIdeal R L :=
      { toSubmodule := M
        lie_mem_left' := by
          intro w z hw
          change w ∈ M at hw
          change ⁅w, z⁆ ∈ M
          induction hw using Submodule.span_induction with
          | mem _ ha =>
            rcases ha with ⟨x, hx, y, hy, rfl⟩
            have heq : ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ :=
              eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie x y z).symm
            rw [heq]
            exact Submodule.sub_mem M
              (LeftLeibnizAlgebra.lie_mem_bracketSubmodule hx (I.lie_mem_left hy))
              (LeftLeibnizAlgebra.lie_mem_bracketSubmodule hy (I.lie_mem_left hx))
          | zero => simp
          | add _ _ _ _ ha hb => rw [LeftLeibnizRing.add_lie]; exact Submodule.add_mem M ha hb
          | smul r _ _ ha => rw [LeftLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem M r ha
        lie_mem_right' := by
          intro z w hw
          change w ∈ M at hw
          change ⁅z, w⁆ ∈ M
          induction hw using Submodule.span_induction with
          | mem _ ha =>
            rcases ha with ⟨x, hx, y, hy, rfl⟩
            rw [LeftLeibnizRing.leibniz_lie]
            exact Submodule.add_mem M
              (LeftLeibnizAlgebra.lie_mem_bracketSubmodule (I.lie_mem_right hx) hy)
              (LeftLeibnizAlgebra.lie_mem_bracketSubmodule hx (I.lie_mem_right hy))
          | zero => simp
          | add _ _ _ _ ha hb => rw [LeftLeibnizRing.lie_add]; exact Submodule.add_mem M ha hb
          | smul r _ _ ha => rw [LeftLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem M r ha }
    have hle : idealBracket I I ≤ K :=
      idealSpan_le.mpr fun _ ⟨x, hx, y, hy, h⟩ ↦
        h ▸ LeftLeibnizAlgebra.lie_mem_bracketSubmodule (U := I.toSubmodule) hx hy
    exact hle
  · rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]
    intro x hx y hy
    exact lie_mem_idealBracket hx hy

/-- Left distributivity of `idealBracket` over binary suprema. -/
theorem idealBracket_sup_left (I₁ I₂ J : LeftLeibnizIdeal R L) :
    idealBracket (I₁ ⊔ I₂) J = idealBracket I₁ J ⊔ idealBracket I₂ J := by
  refine le_antisymm (idealSpan_le.mpr ?_)
    (sup_le (idealBracket_mono le_sup_left le_rfl) (idealBracket_mono le_sup_right le_rfl))
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rcases mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
  rw [LeftLeibnizRing.add_lie]
  exact add_mem (le_sup_left (a := idealBracket I₁ J) (lie_mem_idealBracket ha hy))
    (le_sup_right (b := idealBracket I₂ J) (lie_mem_idealBracket hb hy))

/-- Right distributivity of `idealBracket` over binary suprema. -/
theorem idealBracket_sup_right (I J₁ J₂ : LeftLeibnizIdeal R L) :
    idealBracket I (J₁ ⊔ J₂) = idealBracket I J₁ ⊔ idealBracket I J₂ := by
  refine le_antisymm (idealSpan_le.mpr ?_)
    (sup_le (idealBracket_mono le_rfl le_sup_left) (idealBracket_mono le_rfl le_sup_right))
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rcases mem_sup.mp hy with ⟨a, ha, b, hb, rfl⟩
  rw [LeftLeibnizRing.lie_add]
  exact add_mem (le_sup_left (a := idealBracket I J₁) (lie_mem_idealBracket hx ha))
    (le_sup_right (b := idealBracket I J₂) (lie_mem_idealBracket hx hb))

/-- Monotonicity of `LeftLeibnizIdeal.map`. -/
theorem map_le_map {L₂ : Type w} [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
    (f : LeibnizHom R L L₂) {I₁ I₂ : LeftLeibnizIdeal R L} (h : I₁ ≤ I₂) :
    I₁.map f ≤ I₂.map f :=
  map_le_iff_le_comap.mpr (h.trans (map_le_iff_le_comap.mp le_rfl))

/-- Surjective left Leibniz homomorphisms preserve `idealBracket`. -/
theorem map_idealBracket_of_surjective {L₂ : Type w} [LeftLeibnizRing L₂]
    [LeftLeibnizAlgebra R L₂] {f : LeibnizHom R L L₂} (hf : Function.Surjective f)
    (I J : LeftLeibnizIdeal R L) :
    (idealBracket I J).map f = idealBracket (I.map f) (J.map f) := by
  refine le_antisymm (map_le_iff_le_comap.mpr (idealSpan_le.mpr ?_)) (idealSpan_le.mpr ?_)
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    change f ⁅x, y⁆ ∈ idealBracket (I.map f) (J.map f)
    rw [f.map_lie]
    exact lie_mem_idealBracket (mem_map f hx) (mem_map f hy)
  · rintro _ ⟨_, hx', _, hy', rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_map_of_surjective hf).mp hx'
    obtain ⟨y, hy, rfl⟩ := (mem_map_of_surjective hf).mp hy'
    rw [← f.map_lie]
    exact mem_map f (lie_mem_idealBracket hx hy)

/-- Quotient-correspondence identity `(J.map I.mkQ).comap I.mkQ = J ⊔ I`. -/
theorem comap_map_mkQ_eq_sup (I J : LeftLeibnizIdeal R L) :
    (J.map I.mkQ).comap I.mkQ = J ⊔ I := by
  ext x
  rw [mem_comap, mem_map_of_surjective I.mkQ_surjective, mem_sup]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hsub : x - y ∈ I := by
      rw [← I.mkQ_eq_zero_iff, map_sub, hyx, sub_self]
    exact ⟨y, hy, x - y, hsub, add_sub_cancel y x⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    refine ⟨y, hy, ?_⟩
    rw [map_add, (I.mkQ_eq_zero_iff).mpr hz, add_zero]

/-- Canonical equivalence `L ⧸ (⊥ : LeftLeibnizIdeal R L) ≃ L`. -/
noncomputable def quotEquivOfBot : LeibnizEquiv R (L ⧸ (⊥ : LeftLeibnizIdeal R L)) L where
  toLinearEquiv := Submodule.quotEquivOfEqBot _ bot_toSubmodule
  map_lie' x y := by
    induction x, y using Quotient.inductionOn₂ with | _ a b => rfl

@[simp] theorem quotEquivOfBot_mk (x : L) :
    quotEquivOfBot ((⊥ : LeftLeibnizIdeal R L).mkQ x) = x := by
  unfold quotEquivOfBot; rfl

end LatticeAndBracket

end LeftLeibnizIdeal

namespace LeftLeibnizAlgebra

section DerivedSeries

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- `[Leib(L), I] = ⊥` for every two-sided ideal `I`. -/
@[simp] theorem idealBracket_leibnizKernelIdeal_left (I : LeftLeibnizIdeal R L) :
    LeftLeibnizIdeal.idealBracket (leibnizKernelIdeal R L) I = ⊥ := by
  rw [eq_bot_iff, LeftLeibnizIdeal.idealBracket_def, LeftLeibnizIdeal.idealSpan_le]
  rintro _ ⟨x, hx, y, _, rfl⟩
  exact LeftLeibnizIdeal.mem_bot.mpr (lie_eq_zero_of_mem_leibnizKernel hx y)

/-- `[⊤, ⊤] = derivedIdeal R L` as two-sided ideals. -/
@[simp] theorem idealBracket_top_top_eq_derivedIdeal :
    LeftLeibnizIdeal.idealBracket (⊤ : LeftLeibnizIdeal R L) ⊤ = derivedIdeal R L := by
  apply LeftLeibnizIdeal.toSubmodule_injective
  rw [LeftLeibnizIdeal.idealBracket_self_toSubmodule, derivedIdeal_toSubmodule,
    LeftLeibnizIdeal.top_toSubmodule]

/-- The finite derived series of a left Leibniz algebra: `L^(0) = ⊤` and
`L^(k + 1) = [L^(k), L^(k)]`. -/
def derivedSeries : ℕ → LeftLeibnizIdeal R L
  | 0 => ⊤
  | k + 1 => LeftLeibnizIdeal.idealBracket (derivedSeries k) (derivedSeries k)

/-- The transfinite derived series `L^(α)` indexed by ordinals `α : Ordinal.{v}`. -/
noncomputable def transfiniteDerivedSeries (α : Ordinal.{v}) : LeftLeibnizIdeal R L :=
  Ordinal.limitRecOn α ⊤ (fun _ I ↦ LeftLeibnizIdeal.idealBracket I I)
    fun o _ rec ↦ ⨅ β : Set.Iio o, rec β.val β.property

variable {R L}

@[simp] theorem derivedSeries_zero : derivedSeries R L 0 = ⊤ := by
  conv_lhs => unfold derivedSeries

@[simp] theorem derivedSeries_succ (k : ℕ) :
    derivedSeries R L (k + 1) =
      LeftLeibnizIdeal.idealBracket (derivedSeries R L k) (derivedSeries R L k) := by
  conv_lhs => unfold derivedSeries

/-- `derivedSeries R L 1` equals `derivedIdeal R L`. -/
theorem derivedSeries_one : derivedSeries R L 1 = derivedIdeal R L :=
  idealBracket_top_top_eq_derivedIdeal R L

/-- The derived series is antitone (`L^(k + 1) ≤ L^(k)`). -/
theorem derivedSeries_antitone : Antitone (derivedSeries R L) :=
  antitone_nat_of_succ_le fun _ ↦ LeftLeibnizIdeal.idealBracket_le_left _ _

@[simp] theorem transfiniteDerivedSeries_zero : transfiniteDerivedSeries R L 0 = ⊤ :=
  Ordinal.limitRecOn_zero ..

/-- Successor step of `transfiniteDerivedSeries`. -/
theorem transfiniteDerivedSeries_add_one (α : Ordinal.{v}) :
    transfiniteDerivedSeries R L (α + 1) =
      LeftLeibnizIdeal.idealBracket (transfiniteDerivedSeries R L α)
        (transfiniteDerivedSeries R L α) :=
  Ordinal.limitRecOn_add_one ..

/-- Limit ordinal value of `transfiniteDerivedSeries`. -/
theorem transfiniteDerivedSeries_limit {o : Ordinal.{v}} (ho : Order.IsSuccLimit o) :
    transfiniteDerivedSeries R L o =
      ⨅ μ : Set.Iio o, transfiniteDerivedSeries R L μ.val :=
  Ordinal.limitRecOn_limit _ _ _ _ ho

/-- The transfinite derived series is antitone. -/
theorem transfiniteDerivedSeries_antitone : Antitone (transfiniteDerivedSeries R L) := by
  intro μ ν hμν
  induction ν using Ordinal.limitRecOn generalizing μ with
  | zero => rw [nonpos_iff_eq_zero.mp hμν]
  | add_one ν ih =>
    rcases eq_or_lt_of_le hμν with rfl | hlt
    · exact le_rfl
    · rw [transfiniteDerivedSeries_add_one]
      exact (LeftLeibnizIdeal.idealBracket_le_left _ _).trans (ih (Order.lt_add_one_iff.mp hlt))
  | limit o ho _ =>
    rcases eq_or_lt_of_le hμν with rfl | hlt
    · exact le_rfl
    · rw [transfiniteDerivedSeries_limit ho]
      exact iInf_le (fun x : Set.Iio o ↦ transfiniteDerivedSeries R L x.val) ⟨μ, hlt⟩

/-- At natural numbers, `transfiniteDerivedSeries R L k` agrees with `derivedSeries R L k`. -/
theorem transfiniteDerivedSeries_nat_eq_derivedSeries (k : ℕ) :
    transfiniteDerivedSeries R L (k : Ordinal.{v}) = derivedSeries R L k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add_one, transfiniteDerivedSeries_add_one, ih, derivedSeries_succ]

/-- The Leibniz kernel ideal `Leib(L)` is contained in `L^(1) = [L, L]`. -/
theorem leibnizKernelIdeal_le_derivedSeries_one :
    leibnizKernelIdeal R L ≤ derivedSeries R L 1 := by
  rw [derivedSeries_one]
  exact leibnizKernel_le_derivedIdeal

/-- Surjective homomorphisms commute with the derived series. -/
theorem map_derivedSeries_of_surjective {L₂ : Type w} [LeftLeibnizRing L₂]
    [LeftLeibnizAlgebra R L₂] {f : LeibnizHom R L L₂} (hf : Function.Surjective f) (k : ℕ) :
    (derivedSeries R L k).map f = derivedSeries R L₂ k := by
  induction k with
  | zero =>
    ext y
    rw [derivedSeries_zero, derivedSeries_zero, LeftLeibnizIdeal.mem_map_of_surjective hf]
    exact ⟨fun _ ↦ trivial, fun _ ↦ let ⟨x, hx⟩ := hf y; ⟨x, trivial, hx⟩⟩
  | succ k ih =>
    rw [derivedSeries_succ, LeftLeibnizIdeal.map_idealBracket_of_surjective hf, ih,
      derivedSeries_succ]

/-- The derived series of `L ⧸ I` is the image of the derived series of `L`. -/
theorem derivedSeries_quotient (I : LeftLeibnizIdeal R L) (k : ℕ) :
    derivedSeries R (L ⧸ I) k = (derivedSeries R L k).map I.mkQ :=
  (map_derivedSeries_of_surjective I.mkQ_surjective k).symm

/-- `derivedSeries R (L ⧸ I) k = ⊥` if and only if `derivedSeries R L k ≤ I`. -/
theorem derivedSeries_quotient_eq_bot_iff (I : LeftLeibnizIdeal R L) (k : ℕ) :
    derivedSeries R (L ⧸ I) k = ⊥ ↔ derivedSeries R L k ≤ I := by
  rw [derivedSeries_quotient, eq_bot_iff, LeftLeibnizIdeal.le_def]
  constructor
  · intro h x hx
    exact I.mkQ_eq_zero_iff.mp (LeftLeibnizIdeal.mem_bot.mp (h (LeftLeibnizIdeal.mem_map I.mkQ hx)))
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := (LeftLeibnizIdeal.mem_map_of_surjective I.mkQ_surjective).mp hy
    exact LeftLeibnizIdeal.mem_bot.mpr (I.mkQ_eq_zero_iff.mpr (h hx))

/-- The `k`-th derived ideal of a subalgebra `H` lies inside `derivedSeries R L k`. -/
theorem derivedSeries_subalgebra_le (H : LeftLeibnizSubalgebra R L) (k : ℕ) :
    Subtype.val '' (derivedSeries R H k : Set H) ⊆ (derivedSeries R L k : Set L) := by
  induction k with
  | zero => rintro _ ⟨_, _, rfl⟩; trivial
  | succ k ih =>
    rintro _ ⟨x, hx, rfl⟩
    rw [derivedSeries_succ] at hx ⊢
    induction hx using LeftLeibnizIdeal.idealSpan_induction with
    | mem _ ha =>
      rcases ha with ⟨a, ha, b, hb, rfl⟩
      exact LeftLeibnizIdeal.lie_mem_idealBracket (ih ⟨a, ha, rfl⟩) (ih ⟨b, hb, rfl⟩)
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul r _ _ ha => exact SMulMemClass.smul_mem r ha
    | lie_left _ _ _ ha => exact LeftLeibnizIdeal.lie_mem_left _ ha
    | lie_right _ _ _ ha => exact LeftLeibnizIdeal.lie_mem_right _ ha

variable (R L) in
/-- A left Leibniz algebra is *abelian* if `L^(1) = ⊥`. -/
def IsAbelian : Prop :=
  derivedSeries R L 1 = ⊥

/-- Definitional characterization of `IsAbelian`. -/
theorem isAbelian_def : IsAbelian R L ↔ derivedSeries R L 1 = ⊥ := Iff.rfl

/-- A left Leibniz algebra is abelian if and only if all brackets vanish. -/
theorem isAbelian_iff_bracket_eq_zero : IsAbelian R L ↔ ∀ x y : L, ⁅x, y⁆ = 0 := by
  rw [isAbelian_def, derivedSeries_succ, derivedSeries_zero, eq_bot_iff]
  constructor
  · intro h x y
    exact LeftLeibnizIdeal.mem_bot.mp (h (LeftLeibnizIdeal.lie_mem_idealBracket trivial trivial))
  · intro h
    rw [LeftLeibnizIdeal.idealBracket_def, LeftLeibnizIdeal.idealSpan_le]
    rintro _ ⟨x, _, y, _, rfl⟩
    exact LeftLeibnizIdeal.mem_bot.mpr (h x y)

/-- The Leibniz kernel ideal `Leib(L)` is abelian. -/
theorem isAbelian_leibnizKernelIdeal : IsAbelian R (leibnizKernelIdeal R L) := by
  rw [isAbelian_iff_bracket_eq_zero]
  intro x y
  ext
  exact lie_eq_zero_of_mem_leibnizKernel x.property y.val

variable (R L) in
/-- A left Leibniz algebra is *solvable* if `L^(k) = ⊥` for some `k : ℕ`. -/
def IsSolvable : Prop :=
  ∃ k : ℕ, derivedSeries R L k = ⊥

/-- Definitional characterization of `IsSolvable`. -/
theorem isSolvable_def : IsSolvable R L ↔ ∃ k : ℕ, derivedSeries R L k = ⊥ := Iff.rfl

/-- Every abelian left Leibniz algebra is solvable. -/
theorem IsAbelian.isSolvable (h : IsAbelian R L) : IsSolvable R L := ⟨1, h⟩

/-- Any surjective homomorphic image of a solvable left Leibniz algebra is solvable. -/
theorem isSolvable_of_surjective {L₂ : Type w} [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]
    {f : LeibnizHom R L L₂} (hf : Function.Surjective f) (h : IsSolvable R L) :
    IsSolvable R L₂ := by
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [← map_derivedSeries_of_surjective hf k, hk, eq_bot_iff]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (LeftLeibnizIdeal.mem_map_of_surjective hf).mp hy
  rw [LeftLeibnizIdeal.mem_bot] at hx
  subst hx
  simp

/-- Every subalgebra of a solvable left Leibniz algebra is solvable. -/
theorem isSolvable_of_subalgebra (H : LeftLeibnizSubalgebra R L) (h : IsSolvable R L) :
    IsSolvable R H := by
  rcases h with ⟨k, hk⟩
  refine ⟨k, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hmem : (x : L) ∈ derivedSeries R L k := derivedSeries_subalgebra_le H k ⟨x, hx, rfl⟩
  rw [hk, LeftLeibnizIdeal.mem_bot] at hmem
  exact Subtype.ext hmem

/-- The derived series of a two-sided ideal `I` computed inside `L`. -/
def idealDerivedSeries (I : LeftLeibnizIdeal R L) : ℕ → LeftLeibnizIdeal R L
  | 0 => I
  | n + 1 => LeftLeibnizIdeal.idealBracket (idealDerivedSeries I n) (idealDerivedSeries I n)

@[simp] theorem idealDerivedSeries_zero (I : LeftLeibnizIdeal R L) :
    idealDerivedSeries I 0 = I := by
  conv_lhs => unfold idealDerivedSeries

@[simp] theorem idealDerivedSeries_succ (I : LeftLeibnizIdeal R L) (n : ℕ) :
    idealDerivedSeries I (n + 1) =
      LeftLeibnizIdeal.idealBracket (idealDerivedSeries I n) (idealDerivedSeries I n) := by
  conv_lhs => unfold idealDerivedSeries

/-- `idealDerivedSeries I` is monotone in `I`. -/
theorem idealDerivedSeries_mono {I J : LeftLeibnizIdeal R L} (hIJ : I ≤ J) (n : ℕ) :
    idealDerivedSeries I n ≤ idealDerivedSeries J n := by
  induction n with
  | zero => exact hIJ
  | succ n ih => exact LeftLeibnizIdeal.idealBracket_mono ih ih

/-- Every term of `idealDerivedSeries I` is contained in `I`. -/
theorem idealDerivedSeries_le_self (I : LeftLeibnizIdeal R L) (n : ℕ) :
    idealDerivedSeries I n ≤ I := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (LeftLeibnizIdeal.idealBracket_le_left _ _).trans ih

/-- `idealDerivedSeries I` is antitone. -/
theorem idealDerivedSeries_antitone (I : LeftLeibnizIdeal R L) :
    Antitone (idealDerivedSeries I) :=
  antitone_nat_of_succ_le fun _ ↦ LeftLeibnizIdeal.idealBracket_le_left _ _

/-- If `L^(m) ≤ I` for an ideal `I`, then `L^(m + n) ≤ idealDerivedSeries I n`. -/
theorem derivedSeries_add_le (I : LeftLeibnizIdeal R L) {m : ℕ} (hm : derivedSeries R L m ≤ I)
    (n : ℕ) : derivedSeries R L (m + n) ≤ idealDerivedSeries I n := by
  induction n with
  | zero => exact hm
  | succ n ih =>
    rw [← Nat.add_assoc, derivedSeries_succ, idealDerivedSeries_succ]
    exact LeftLeibnizIdeal.idealBracket_mono ih ih

/-- Elements of `idealDerivedSeries I n` coincide with the image in `L` of
`derivedSeries R I n`. -/
theorem mem_idealDerivedSeries_iff (I : LeftLeibnizIdeal R L) (n : ℕ) (x : L) :
    x ∈ idealDerivedSeries I n ↔
      ∃ hx : x ∈ I, (⟨x, hx⟩ : I) ∈ derivedSeries R I n := by
  induction n generalizing x with
  | zero => exact ⟨fun hx ↦ ⟨hx, trivial⟩, fun ⟨hx, _⟩ ↦ hx⟩
  | succ n ih =>
    have heq : (idealDerivedSeries I (n + 1)).toSubmodule =
        (derivedSeries R I (n + 1)).toSubmodule.map I.toSubmodule.subtype := by
      rw [idealDerivedSeries_succ, LeftLeibnizIdeal.idealBracket_self_toSubmodule,
        derivedSeries_succ, LeftLeibnizIdeal.idealBracket_self_toSubmodule,
        bracketSubmodule_def, bracketSubmodule_def, Submodule.map_span]
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, LeftLeibnizIdeal.mem_toSubmodule,
        Submodule.coe_subtype]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        obtain ⟨haI, ha'⟩ := (ih a).mp ha
        obtain ⟨hbI, hb'⟩ := (ih b).mp hb
        exact ⟨⁅(⟨a, haI⟩ : I), (⟨b, hbI⟩ : I)⁆, ⟨⟨a, haI⟩, ha', ⟨b, hbI⟩, hb', rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, ha', b, hb', rfl⟩, rfl⟩
        exact ⟨a.val, (ih a.val).mpr ⟨a.property, ha'⟩, b.val,
            (ih b.val).mpr ⟨b.property, hb'⟩, rfl⟩
    rw [← LeftLeibnizIdeal.mem_toSubmodule, heq, Submodule.mem_map]
    exact ⟨fun ⟨⟨_, hyI⟩, hy, hyx⟩ ↦ hyx ▸ ⟨hyI, hy⟩, fun ⟨hxI, hx⟩ ↦ ⟨⟨x, hxI⟩, hx, rfl⟩⟩

/-- If `I` is a solvable ideal of `L` and `L ⧸ I` is solvable, then `L` is solvable. -/
theorem isSolvable_of_ideal_and_quotient (I : LeftLeibnizIdeal R L) (hI : IsSolvable R I)
    (hQ : IsSolvable R (L ⧸ I)) : IsSolvable R L := by
  rcases hQ with ⟨m, hm⟩
  rcases hI with ⟨n, hn⟩
  rw [derivedSeries_quotient_eq_bot_iff] at hm
  refine ⟨m + n, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  obtain ⟨hxI, hx'⟩ := (mem_idealDerivedSeries_iff I n x).mp (derivedSeries_add_le I hm n hx)
  rw [hn, LeftLeibnizIdeal.mem_bot, Subtype.ext_iff] at hx'
  change x = 0 at hx'
  subst hx'
  exact zero_mem _

/-- The supremum `I ⊔ J` of two solvable ideals of a left Leibniz algebra is solvable. -/
theorem isSolvable_sup {I J : LeftLeibnizIdeal R L} (hI : IsSolvable R I) (hJ : IsSolvable R J) :
    IsSolvable R ↥(I ⊔ J) := by
  let K : LeftLeibnizIdeal R ↥(I ⊔ J) :=
    { toSubmodule := Submodule.comap (I ⊔ J).toSubmodule.subtype I.toSubmodule
      lie_mem_left' := fun hx ↦ I.lie_mem_left hx
      lie_mem_right' := fun hy ↦ I.lie_mem_right hy }
  have hK : IsSolvable R K := by
    let φ : LeibnizHom R K I :=
      { toFun := fun x ↦ ⟨x.val.val, x.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_lie' := fun _ _ ↦ rfl }
    have hφ : Function.Surjective φ := fun x ↦
      ⟨⟨⟨x.val, (le_sup_left : I ≤ I ⊔ J) x.property⟩, x.property⟩, Subtype.ext rfl⟩
    rcases hI with ⟨n, hn⟩
    refine ⟨n, eq_bot_iff.mpr fun x hx ↦ ?_⟩
    have hmem : φ x ∈ derivedSeries R I n := by
      rw [← map_derivedSeries_of_surjective hφ n]
      exact LeftLeibnizIdeal.mem_map φ hx
    rw [hn, LeftLeibnizIdeal.mem_bot] at hmem
    exact LeftLeibnizIdeal.mem_bot.mpr
      (Subtype.ext (Subtype.ext (congrArg (fun z : I ↦ (z : L)) hmem)))
  let ψ : LeibnizHom R J (↥(I ⊔ J) ⧸ K) :=
    { toFun := fun y ↦ K.mkQ ⟨y.val, (le_sup_right : J ≤ I ⊔ J) y.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun _ _ ↦ rfl }
  have hψ : Function.Surjective ψ := fun q ↦ by
    obtain ⟨x, rfl⟩ := K.mkQ_surjective q
    rcases Submodule.mem_sup.mp x.property with ⟨a, ha, b, hb, hab⟩
    refine ⟨⟨b, hb⟩, ?_⟩
    change K.mkQ ⟨b, _⟩ = K.mkQ x
    rw [K.mkQ_apply, K.mkQ_apply]
    apply (Submodule.Quotient.eq K.toSubmodule).mpr
    change b - x.val ∈ I.toSubmodule
    rw [show b - x.val = -a by rw [← hab]; abel]
    exact neg_mem ha
  exact isSolvable_of_ideal_and_quotient K hK (isSolvable_of_surjective hψ hJ)

variable (R L) in
/-- The solvable radical of a left Leibniz algebra, defined as the supremum of all solvable
two-sided ideals. -/
def solvableRadical : LeftLeibnizIdeal R L :=
  sSup {I : LeftLeibnizIdeal R L | IsSolvable R I}

/-- Definitional characterization of `solvableRadical`. -/
theorem solvableRadical_def :
    solvableRadical R L = sSup {I : LeftLeibnizIdeal R L | IsSolvable R I} := by
  unfold solvableRadical; rfl

/-- Every solvable ideal is contained in `solvableRadical R L`. -/
theorem le_solvableRadical_of_isSolvable {I : LeftLeibnizIdeal R L} (hI : IsSolvable R I) :
    I ≤ solvableRadical R L :=
  le_sSup hI

/-- The Leibniz kernel ideal `Leib(L)` is contained in `solvableRadical R L`. -/
theorem leibnizKernelIdeal_le_solvableRadical :
    leibnizKernelIdeal R L ≤ solvableRadical R L :=
  le_solvableRadical_of_isSolvable isAbelian_leibnizKernelIdeal.isSolvable

/-- If `LeftLeibnizIdeal R L` satisfies ACC (`WellFoundedGT`), then `solvableRadical R L` is
itself solvable. -/
theorem isSolvable_solvableRadical_of_wellFoundedGT [WellFoundedGT (LeftLeibnizIdeal R L)] :
    IsSolvable R (solvableRadical R L) := by
  let S : Set (LeftLeibnizIdeal R L) := {I : LeftLeibnizIdeal R L | IsSolvable R I}
  have hne : S.Nonempty := ⟨⊥, ⟨0, eq_bot_iff.mpr fun ⟨x, hx⟩ _ ↦
    Subtype.ext (LeftLeibnizIdeal.mem_bot.mp hx)⟩⟩
  obtain ⟨M, hMS, hmax⟩ := wellFounded_gt.has_min S hne
  have hle : solvableRadical R L ≤ M := sSup_le fun I hIS ↦ by
    have heq : I ⊔ M = M := by
      by_contra hne'
      exact hmax (I ⊔ M) (isSolvable_sup hIS hMS) (lt_of_le_of_ne le_sup_right (Ne.symm hne'))
    exact heq ▸ le_sup_left
  let N : LeftLeibnizSubalgebra R M :=
    { toSubmodule := Submodule.comap M.toSubmodule.subtype (solvableRadical R L).toSubmodule
      lie_mem' := fun hx _ ↦ (solvableRadical R L).lie_mem_left hx }
  obtain ⟨k, hk⟩ := isSolvable_of_subalgebra N hMS
  have hmem_k : ∀ (m : ℕ) (x : ↥(solvableRadical R L)),
      x ∈ derivedSeries R (solvableRadical R L) m →
      (⟨⟨x.val, hle x.property⟩, x.property⟩ : N) ∈ derivedSeries R N m := by
    intro m
    induction m with
    | zero => intro _ _; trivial
    | succ m ih =>
      intro x hx
      rw [derivedSeries_succ] at hx ⊢
      induction hx using LeftLeibnizIdeal.idealSpan_induction with
      | mem _ ha =>
        rcases ha with ⟨a, ha, b, hb, rfl⟩
        exact LeftLeibnizIdeal.lie_mem_idealBracket (ih a ha) (ih b hb)
      | zero => exact zero_mem _
      | add _ _ _ _ ha hb => exact add_mem ha hb
      | smul r _ _ ha => exact SMulMemClass.smul_mem r ha
      | lie_left a y _ ha =>
        change ⁅(⟨⟨a.val, hle a.property⟩, a.property⟩ : N),
            (⟨⟨y.val, hle y.property⟩, y.property⟩ : N)⁆ ∈ _
        exact LeftLeibnizIdeal.lie_mem_left _ ha
      | lie_right x a _ ha =>
        change ⁅(⟨⟨x.val, hle x.property⟩, x.property⟩ : N),
            (⟨⟨a.val, hle a.property⟩, a.property⟩ : N)⁆ ∈ _
        exact LeftLeibnizIdeal.lie_mem_right _ ha
  refine ⟨k, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hyk := hmem_k k x hx
  rw [hk, LeftLeibnizIdeal.mem_bot, Subtype.ext_iff, Subtype.ext_iff] at hyk
  exact Subtype.ext hyk

end DerivedSeries

section LowerAndUpperCentral

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Two-sided ideal lower central series: `γ_0 = ⊤`, `γ_{k+1} = [⊤, γ_k] ⊔ [γ_k, ⊤]`. -/
def twoSidedLowerCentralSeries : ℕ → LeftLeibnizIdeal R L
  | 0 => ⊤
  | k + 1 =>
    LeftLeibnizIdeal.idealBracket ⊤ (twoSidedLowerCentralSeries k) ⊔
      LeftLeibnizIdeal.idealBracket (twoSidedLowerCentralSeries k) ⊤

/-- The hypercenter `ζ_*(L) = ⨆ α, upperCentralSeries R L α` of a left Leibniz algebra. -/
noncomputable def hypercenter : LeftLeibnizIdeal R L :=
  upperDHypercenter L (adSubalgebra R L) le_rfl

variable {R L}

@[simp] theorem twoSidedLowerCentralSeries_zero : twoSidedLowerCentralSeries R L 0 = ⊤ := by
  conv_lhs => unfold twoSidedLowerCentralSeries; rfl

@[simp] theorem twoSidedLowerCentralSeries_succ (k : ℕ) :
    twoSidedLowerCentralSeries R L (k + 1) =
      LeftLeibnizIdeal.idealBracket ⊤ (twoSidedLowerCentralSeries R L k) ⊔
        LeftLeibnizIdeal.idealBracket (twoSidedLowerCentralSeries R L k) ⊤ := by
  conv_lhs => unfold twoSidedLowerCentralSeries

/-- The two-sided ideal lower central series coincides with `lowerCentralSeries R L (k + 1)`
from `CentralSeries`. -/
theorem twoSidedLowerCentralSeries_toSubmodule (k : ℕ) :
    (twoSidedLowerCentralSeries R L k).toSubmodule =
      lowerCentralSeries R L ((k + 1 : ℕ) : Ordinal.{v}) := by
  induction k with
  | zero => simp [lowerCentralSeries_one]
  | succ k ih =>
    have hge1 : (1 : Ordinal.{v}) ≤ ((k + 1 : ℕ) : Ordinal.{v}) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hsucc : ((k + 2 : ℕ) : Ordinal.{v}) = ((k + 1 : ℕ) : Ordinal.{v}) + 1 := by
      rw [Nat.cast_add_one]
    have hL : LeftLeibnizIdeal.idealBracket ⊤ (twoSidedLowerCentralSeries R L k) ≤
        lowerDCentralSeriesIdeal L (adSubalgebra R L) le_rfl (k + 1) := by
      rw [LeftLeibnizIdeal.idealBracket_def, LeftLeibnizIdeal.idealSpan_le]
      rintro _ ⟨a, _, b, hb, rfl⟩
      change ⁅a, b⁆ ∈ lowerDCentralSeriesIdeal L (adSubalgebra R L) le_rfl (k + 1)
      rw [mem_lowerDCentralSeriesIdeal_iff, ← lowerCentralSeries_def, hsucc,
        lowerCentralSeries_add_one hge1]
      rw [← LeftLeibnizIdeal.mem_toSubmodule, ih] at hb
      exact lie_mem_bracketSubmodule Submodule.mem_top hb
    have hR : LeftLeibnizIdeal.idealBracket (twoSidedLowerCentralSeries R L k) ⊤ ≤
        lowerDCentralSeriesIdeal L (adSubalgebra R L) le_rfl (k + 1) := by
      rw [LeftLeibnizIdeal.idealBracket_def, LeftLeibnizIdeal.idealSpan_le]
      rintro _ ⟨b, hb, a, _, rfl⟩
      change ⁅b, a⁆ ∈ lowerDCentralSeriesIdeal L (adSubalgebra R L) le_rfl (k + 1)
      rw [mem_lowerDCentralSeriesIdeal_iff]
      have hbr := dBracket_lowerDCentralSeries_le L (adSubalgebra R L) le_rfl
        (Nat.succ_le_succ (Nat.zero_le k)) le_rfl
      rw [← LeftLeibnizIdeal.mem_toSubmodule, ih] at hb
      exact hbr (lie_mem_bracketSubmodule hb
        (by rw [← lowerCentralSeries_def, Nat.cast_one, lowerCentralSeries_one]; trivial))
    have hle₁ : (twoSidedLowerCentralSeries R L (k + 1)).toSubmodule ≤
        lowerCentralSeries R L ((k + 2 : ℕ) : Ordinal.{v}) :=
      (LeftLeibnizIdeal.toSubmodule_le_toSubmodule.mpr (sup_le hL hR)).trans
        (lowerDCentralSeriesIdeal_toSubmodule L (adSubalgebra R L) le_rfl (k + 1)).le
    have hle₂ : lowerCentralSeries R L ((k + 2 : ℕ) : Ordinal.{v}) ≤
        (twoSidedLowerCentralSeries R L (k + 1)).toSubmodule := by
      rw [hsucc, lowerCentralSeries_add_one hge1, bracketSubmodule_le_iff]
      intro a _ b hb
      rw [← ih] at hb
      exact LeftLeibnizIdeal.mem_sup.mpr ⟨_, LeftLeibnizIdeal.lie_mem_idealBracket trivial hb,
        0, zero_mem _, add_zero _⟩
    exact le_antisymm hle₁ hle₂

/-- `twoSidedLowerCentralSeries R L k = lowerDCentralSeriesIdeal L (adSubalgebra R L) le_rfl k`. -/
theorem twoSidedLowerCentralSeries_eq_lowerDCentralSeriesIdeal (k : ℕ) :
    twoSidedLowerCentralSeries R L k =
      lowerDCentralSeriesIdeal L (adSubalgebra R L) le_rfl k :=
  LeftLeibnizIdeal.toSubmodule_injective (twoSidedLowerCentralSeries_toSubmodule k)

/-- Every term of the derived series lies inside `twoSidedLowerCentralSeries R L k`. -/
theorem derivedSeries_le_twoSidedLowerCentralSeries (k : ℕ) :
    derivedSeries R L k ≤ twoSidedLowerCentralSeries R L k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [derivedSeries_succ, twoSidedLowerCentralSeries_succ]
    exact (LeftLeibnizIdeal.idealBracket_mono le_top ih).trans le_sup_left

/-- The `k`-th term of `twoSidedLowerCentralSeries` of a subalgebra `H` lies inside that of
`L`. -/
theorem twoSidedLowerCentralSeries_subalgebra_le (H : LeftLeibnizSubalgebra R L) (k : ℕ) :
    Subtype.val '' (twoSidedLowerCentralSeries R H k : Set H) ⊆
      (twoSidedLowerCentralSeries R L k : Set L) := by
  induction k with
  | zero => rintro _ ⟨_, _, rfl⟩; trivial
  | succ k ih =>
    rintro _ ⟨x, hx, rfl⟩
    rw [twoSidedLowerCentralSeries_succ] at hx ⊢
    rcases LeftLeibnizIdeal.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    clear hx
    have hA : a.val ∈ LeftLeibnizIdeal.idealBracket ⊤ (twoSidedLowerCentralSeries R L k) := by
      induction ha using LeftLeibnizIdeal.idealSpan_induction with
      | mem _ h0 =>
        rcases h0 with ⟨_, _, u, hu, rfl⟩
        exact LeftLeibnizIdeal.lie_mem_idealBracket trivial (ih ⟨u, hu, rfl⟩)
      | zero => exact zero_mem _
      | add _ _ _ _ h1 h2 => exact add_mem h1 h2
      | smul r _ _ h1 => exact SMulMemClass.smul_mem r h1
      | lie_left _ _ _ h1 => exact LeftLeibnizIdeal.lie_mem_left _ h1
      | lie_right _ _ _ h1 => exact LeftLeibnizIdeal.lie_mem_right _ h1
    have hB : b.val ∈ LeftLeibnizIdeal.idealBracket (twoSidedLowerCentralSeries R L k) ⊤ := by
      induction hb using LeftLeibnizIdeal.idealSpan_induction with
      | mem _ h0 =>
        rcases h0 with ⟨u, hu, _, _, rfl⟩
        exact LeftLeibnizIdeal.lie_mem_idealBracket (ih ⟨u, hu, rfl⟩) trivial
      | zero => exact zero_mem _
      | add _ _ _ _ h1 h2 => exact add_mem h1 h2
      | smul r _ _ h1 => exact SMulMemClass.smul_mem r h1
      | lie_left _ _ _ h1 => exact LeftLeibnizIdeal.lie_mem_left _ h1
      | lie_right _ _ _ h1 => exact LeftLeibnizIdeal.lie_mem_right _ h1
    exact add_mem (LeftLeibnizIdeal.le_def.mp le_sup_left hA)
      (LeftLeibnizIdeal.le_def.mp le_sup_right hB)

variable (R L) in
/-- A left Leibniz algebra is *nilpotent* if `lowerCentralSeries R L (k + 1) = ⊥` (equivalently
`twoSidedLowerCentralSeries R L k = ⊥`) for some `k : ℕ`. -/
def IsNilpotent : Prop :=
  ∃ k : ℕ, lowerCentralSeries R L ((k + 1 : ℕ) : Ordinal.{v}) = ⊥

/-- Definitional characterization of `IsNilpotent`. -/
theorem isNilpotent_def :
    IsNilpotent R L ↔ ∃ k : ℕ, lowerCentralSeries R L ((k + 1 : ℕ) : Ordinal.{v}) = ⊥ :=
  Iff.rfl

/-- Characterization of `IsNilpotent` via `twoSidedLowerCentralSeries`. -/
theorem isNilpotent_iff_twoSidedLowerCentralSeries :
    IsNilpotent R L ↔ ∃ k : ℕ, twoSidedLowerCentralSeries R L k = ⊥ := by
  refine exists_congr fun k ↦ ?_
  rw [← LeftLeibnizIdeal.toSubmodule_inj, twoSidedLowerCentralSeries_toSubmodule,
    LeftLeibnizIdeal.bot_toSubmodule]

/-- Nilpotency is equivalent to `upperCentralSeries R L k = ⊤` for some `k : ℕ`. -/
theorem isNilpotent_iff_upperCentralSeries_eq_top :
    IsNilpotent R L ↔ ∃ k : ℕ, upperCentralSeries R L (k : ℕ) = ⊤ :=
  exists_congr fun k ↦
    lowerDCentralSeries_eq_bot_iff_upperDCentralSeries_eq_top L (adSubalgebra R L) le_rfl k

/-- Every abelian left Leibniz algebra is nilpotent. -/
theorem IsAbelian.isNilpotent (h : IsAbelian R L) : IsNilpotent R L := by
  rw [isNilpotent_iff_twoSidedLowerCentralSeries]
  refine ⟨1, ?_⟩
  rw [twoSidedLowerCentralSeries_succ, twoSidedLowerCentralSeries_zero,
    idealBracket_top_top_eq_derivedIdeal, sup_idem, ← derivedSeries_one]
  exact h

/-- Every nilpotent left Leibniz algebra is solvable. -/
theorem IsNilpotent.isSolvable (h : IsNilpotent R L) : IsSolvable R L := by
  rcases isNilpotent_iff_twoSidedLowerCentralSeries.mp h with ⟨k, hk⟩
  refine ⟨k, eq_bot_iff.mpr ?_⟩
  rw [← hk]
  exact derivedSeries_le_twoSidedLowerCentralSeries k

variable (R L) in
/-- A left Leibniz algebra is *locally nilpotent* if every finitely generated subalgebra is
nilpotent. -/
def IsLocallyNilpotent : Prop :=
  ∀ s : Finset L, IsNilpotent R (LeftLeibnizSubalgebra.subalgebraSpan R L (s : Set L))

/-- Definitional characterization of `IsLocallyNilpotent`. -/
theorem isLocallyNilpotent_def :
    IsLocallyNilpotent R L ↔
      ∀ s : Finset L, IsNilpotent R (LeftLeibnizSubalgebra.subalgebraSpan R L (s : Set L)) :=
  Iff.rfl

/-- Every nilpotent left Leibniz algebra is locally nilpotent. -/
theorem IsNilpotent.isLocallyNilpotent (h : IsNilpotent R L) : IsLocallyNilpotent R L := by
  intro s
  rw [isNilpotent_iff_twoSidedLowerCentralSeries] at h ⊢
  rcases h with ⟨k, hk⟩
  refine ⟨k, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hmem : (x : L) ∈ twoSidedLowerCentralSeries R L k :=
    twoSidedLowerCentralSeries_subalgebra_le _ k ⟨x, hx, rfl⟩
  rw [hk, LeftLeibnizIdeal.mem_bot] at hmem
  exact Subtype.ext hmem

/-- Definitional characterization of `hypercenter`. -/
theorem hypercenter_def :
    hypercenter R L = upperDHypercenter L (adSubalgebra R L) le_rfl := by
  unfold hypercenter; rfl

/-- `hypercenter R L` equals `⨆ ν : Ordinal.{v}, upperCentralSeries R L ν`. -/
theorem hypercenter_eq_iSup :
    hypercenter R L = ⨆ ν : Ordinal.{v}, upperCentralSeries R L ν :=
  upperDHypercenter_eq_iSup L (adSubalgebra R L) le_rfl

/-- Limit ordinal value of `upperCentralSeries R L`. -/
theorem upperCentralSeries_limit {o : Ordinal.{v}} (ho : Order.IsSuccLimit o) :
    upperCentralSeries R L o = ⨆ μ : Set.Iio o, upperCentralSeries R L μ.val :=
  upperDCentralSeries_limit L (adSubalgebra R L) le_rfl ho

/-- Monotonicity of `upperCentralSeries R L`. -/
theorem upperCentralSeries_monotone : Monotone (upperCentralSeries R L) :=
  upperDCentralSeries_mono L (adSubalgebra R L) le_rfl

/-- Membership in `upperCentralSeries R L o` at a limit ordinal `o`. -/
theorem mem_upperCentralSeries_limit_iff {o : Ordinal.{v}} (ho : Order.IsSuccLimit o) {x : L} :
    x ∈ upperCentralSeries R L o ↔ ∃ μ < o, x ∈ upperCentralSeries R L μ :=
  mem_upperDCentralSeries_limit_iff L (adSubalgebra R L) le_rfl ho

variable (R L) in
/-- A left Leibniz algebra is *hypercentral* if `ζ_*(L) = ⊤`. -/
def IsHypercentral : Prop :=
  hypercenter R L = ⊤

/-- Definitional characterization of `IsHypercentral`. -/
theorem isHypercentral_def : IsHypercentral R L ↔ hypercenter R L = ⊤ := Iff.rfl

/-- Every nilpotent left Leibniz algebra is hypercentral. -/
theorem IsNilpotent.isHypercentral (h : IsNilpotent R L) : IsHypercentral R L := by
  rcases isNilpotent_iff_upperCentralSeries_eq_top.mp h with ⟨k, hk⟩
  rw [isHypercentral_def, hypercenter_eq_iSup, eq_top_iff, ← hk]
  exact le_iSup (upperCentralSeries R L) (k : Ordinal.{v})

/-- Every hypercentral left Leibniz algebra is locally nilpotent. -/
theorem IsHypercentral.isLocallyNilpotent (h : IsHypercentral R L) : IsLocallyNilpotent R L := by
  classical
  intro s
  rw [isNilpotent_iff_twoSidedLowerCentralSeries]
  let H := LeftLeibnizSubalgebra.subalgebraSpan R L (s : Set L)
  let sH : Finset H :=
      s.attach.image fun x ↦ ⟨x.val, LeftLeibnizSubalgebra.subset_subalgebraSpan x.property⟩
  have hspanH : LeftLeibnizSubalgebra.subalgebraSpan R H (sH : Set H) = ⊤ := by
    refine le_antisymm le_top ?_
    rintro ⟨x, hx⟩ -
    induction hx using LeftLeibnizSubalgebra.subalgebraSpan_induction with
    | mem y hy =>
      apply LeftLeibnizSubalgebra.subset_subalgebraSpan
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul r _ _ ha => exact SMulMemClass.smul_mem r ha
    | lie _ _ _ _ ha hb => exact LeftLeibnizSubalgebra.lie_mem _ ha hb
  have htop : (⊤ : LeftLeibnizIdeal R H) = LeftLeibnizIdeal.idealSpan R H sH := by
    refine le_antisymm ?_ le_top
    rintro ⟨x, hx⟩ -
    induction hx using LeftLeibnizSubalgebra.subalgebraSpan_induction with
    | mem y hy =>
      apply LeftLeibnizIdeal.subset_idealSpan
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul r _ _ ha => exact SMulMemClass.smul_mem r ha
    | lie x y hx hy ha _ =>
      change ⁅(⟨x, hx⟩ : H), (⟨y, hy⟩ : H)⁆ ∈ _
      exact LeftLeibnizIdeal.lie_mem_left _ ha
  have hfg : ∀ n : ℕ, ∃ F : Finset H,
      twoSidedLowerCentralSeries R H n = LeftLeibnizIdeal.idealSpan R H F := by
    intro n
    induction n with
    | zero => exact ⟨sH, htop⟩
    | succ n ih =>
      rcases ih with ⟨F, hF⟩
      let F' : Finset H :=
        (sH ×ˢ F).image (fun p ↦ ⁅p.1, p.2⁆) ∪ (sH ×ˢ F).image (fun p ↦ ⁅p.2, p.1⁆)
      let K : LeftLeibnizIdeal R H := LeftLeibnizIdeal.idealSpan R H F'
      refine ⟨F', le_antisymm ?_ ?_⟩
      · let M : LeftLeibnizSubalgebra R H :=
          { carrier := {a : H | ∀ b ∈ F, ⁅a, b⁆ ∈ K ∧ ⁅b, a⁆ ∈ K}
            zero_mem' := fun _ _ ↦ ⟨by simp, by simp⟩
            add_mem' := fun ha₁ ha₂ b hb ↦
              ⟨by rw [LeftLeibnizRing.add_lie]; exact add_mem (ha₁ b hb).1 (ha₂ b hb).1,
               by rw [LeftLeibnizRing.lie_add]; exact add_mem (ha₁ b hb).2 (ha₂ b hb).2⟩
            smul_mem' := fun r _ ha b hb ↦
              ⟨by rw [LeftLeibnizAlgebra.smul_lie]; exact SMulMemClass.smul_mem r (ha b hb).1,
               by rw [LeftLeibnizAlgebra.lie_smul]; exact SMulMemClass.smul_mem r (ha b hb).2⟩
            lie_mem' := fun {a₁ a₂} ha₁ ha₂ b hb ↦ by
              refine ⟨?_, ?_⟩
              · have hid : ⁅⁅a₁, a₂⁆, b⁆ = ⁅a₁, ⁅a₂, b⁆⁆ - ⁅a₂, ⁅a₁, b⁆⁆ :=
                  eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie a₁ a₂ b).symm
                rw [hid]
                exact sub_mem (K.lie_mem_right (ha₂ b hb).1) (K.lie_mem_right (ha₁ b hb).1)
              · rw [LeftLeibnizRing.leibniz_lie]
                exact add_mem (K.lie_mem_left (ha₁ b hb).2) (K.lie_mem_right (ha₂ b hb).2) }
        have hsM : (sH : Set H) ⊆ M := fun a ha b hb ↦
          ⟨LeftLeibnizIdeal.subset_idealSpan (Finset.mem_coe.mpr
            (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩))),
           LeftLeibnizIdeal.subset_idealSpan (Finset.mem_coe.mpr
            (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)))⟩
        have hMtop : ∀ a : H, a ∈ M := fun a ↦
          LeftLeibnizSubalgebra.subalgebraSpan_le hsM (hspanH ▸ trivial)
        let J : LeftLeibnizIdeal R H :=
          { carrier := {y : H | ∀ a : H, ⁅a, y⁆ ∈ K ∧ ⁅y, a⁆ ∈ K}
            zero_mem' := fun _ ↦ ⟨by simp, by simp⟩
            add_mem' := fun hy₁ hy₂ a ↦
              ⟨by rw [LeftLeibnizRing.lie_add]; exact add_mem (hy₁ a).1 (hy₂ a).1,
               by rw [LeftLeibnizRing.add_lie]; exact add_mem (hy₁ a).2 (hy₂ a).2⟩
            smul_mem' := fun r _ hy a ↦
              ⟨by rw [LeftLeibnizAlgebra.lie_smul]; exact SMulMemClass.smul_mem r (hy a).1,
               by rw [LeftLeibnizAlgebra.smul_lie]; exact SMulMemClass.smul_mem r (hy a).2⟩
            lie_mem_left' := fun {y z} hy a ↦ by
              refine ⟨?_, ?_⟩
              · rw [LeftLeibnizRing.leibniz_lie]
                exact add_mem (K.lie_mem_left (hy a).1) (hy ⁅a, z⁆).2
              · have hid : ⁅⁅y, z⁆, a⁆ = ⁅y, ⁅z, a⁆⁆ - ⁅z, ⁅y, a⁆⁆ :=
                  eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie y z a).symm
                rw [hid]
                exact sub_mem (hy ⁅z, a⁆).2 (K.lie_mem_right (hy a).2)
            lie_mem_right' := fun {z y} hy a ↦ by
              refine ⟨?_, ?_⟩
              · rw [LeftLeibnizRing.leibniz_lie]
                exact add_mem (hy ⁅a, z⁆).1 (K.lie_mem_right (hy a).1)
              · have hid : ⁅⁅z, y⁆, a⁆ = ⁅z, ⁅y, a⁆⁆ - ⁅y, ⁅z, a⁆⁆ :=
                  eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie z y a).symm
                rw [hid]
                exact sub_mem (K.lie_mem_right (hy a).2) (hy ⁅z, a⁆).2 }
        have hFJ : (F : Set H) ⊆ J := fun b hb a ↦ hMtop a b hb
        rw [twoSidedLowerCentralSeries_succ, hF]
        refine sup_le ?_ ?_
        · rw [LeftLeibnizIdeal.idealBracket_def, LeftLeibnizIdeal.idealSpan_le]
          rintro _ ⟨_, _, _, hy, rfl⟩
          exact (LeftLeibnizIdeal.idealSpan_le.mpr hFJ hy _).1
        · rw [LeftLeibnizIdeal.idealBracket_def, LeftLeibnizIdeal.idealSpan_le]
          rintro _ ⟨_, hy, _, _, rfl⟩
          exact (LeftLeibnizIdeal.idealSpan_le.mpr hFJ hy _).2
      · rw [twoSidedLowerCentralSeries_succ, hF, LeftLeibnizIdeal.idealSpan_le]
        intro z hz
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hz' | hz'
        · rcases Finset.mem_image.mp hz' with ⟨⟨a, b⟩, hab, rfl⟩
          exact LeftLeibnizIdeal.le_def.mp le_sup_left
            (LeftLeibnizIdeal.lie_mem_idealBracket trivial
              (LeftLeibnizIdeal.subset_idealSpan (Finset.mem_product.mp hab).2))
        · rcases Finset.mem_image.mp hz' with ⟨⟨a, b⟩, hab, rfl⟩
          exact LeftLeibnizIdeal.le_def.mp le_sup_right
            (LeftLeibnizIdeal.lie_mem_idealBracket
              (LeftLeibnizIdeal.subset_idealSpan (Finset.mem_product.mp hab).2) trivial)
  let liftZ (α : Ordinal.{v}) : LeftLeibnizIdeal R H :=
    { toSubmodule := Submodule.comap H.toSubmodule.subtype (upperCentralSeries R L α).toSubmodule
      lie_mem_left' := fun hx ↦ (upperCentralSeries R L α).lie_mem_left hx
      lie_mem_right' := fun hy ↦ (upperCentralSeries R L α).lie_mem_right hy }
  have hex_top : ∃ δ : Ordinal.{v}, (⊤ : LeftLeibnizIdeal R H) ≤ liftZ δ := by
    have hmem : ∀ x ∈ s, ∃ α : Ordinal.{v}, x ∈ upperCentralSeries R L α := by
      intro x _
      have hx : x ∈ hypercenter R L := by rw [h]; trivial
      rw [hypercenter_eq_iSup, LeftLeibnizIdeal.mem_iSup_of_directed
        (fun a b ↦ ⟨max a b, upperCentralSeries_monotone (le_max_left a b),
          upperCentralSeries_monotone (le_max_right a b)⟩)] at hx
      exact hx
    choose αs hαs using fun x : {x // x ∈ s} ↦ hmem x.val x.property
    refine ⟨s.attach.sup αs, ?_⟩
    rw [htop, LeftLeibnizIdeal.idealSpan_le]
    intro z hz
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨⟨y, hy⟩, _, rfl⟩
    exact upperCentralSeries_monotone (Finset.le_sup (f := αs) (Finset.mem_attach s ⟨y, hy⟩))
      (hαs ⟨y, hy⟩)
  obtain ⟨δ, hδ⟩ := hex_top
  let S_ord (n : ℕ) : Set Ordinal.{v} :=
    {α : Ordinal.{v} | twoSidedLowerCentralSeries R H n ≤ liftZ α}
  let γ (n : ℕ) : Ordinal.{v} := sInf (S_ord n)
  have hγ_mem (n : ℕ) : twoSidedLowerCentralSeries R H n ≤ liftZ (γ n) :=
    csInf_mem (s := S_ord n) ⟨δ, le_top.trans hδ⟩
  have hstep : ∀ n : ℕ, twoSidedLowerCentralSeries R H n = ⊥ ∨ γ (n + 1) < γ n := by
    intro n
    rcases Ordinal.zero_or_succ_or_isSuccLimit (γ n) with h0 | ⟨β, hβ⟩ | ho
    · left
      have hle := hγ_mem n
      rw [h0] at hle
      refine eq_bot_iff.mpr fun x hx ↦ ?_
      have hx0 : x.val ∈ upperCentralSeries R L 0 := hle hx
      rw [upperCentralSeries_zero, LeftLeibnizIdeal.mem_bot] at hx0
      exact LeftLeibnizIdeal.mem_bot.mpr (Subtype.ext hx0)
    · right
      have hle : twoSidedLowerCentralSeries R H (n + 1) ≤ liftZ β := by
        rw [twoSidedLowerCentralSeries_succ]
        refine sup_le ?_ ?_
        · rw [LeftLeibnizIdeal.idealBracket_def, LeftLeibnizIdeal.idealSpan_le]
          rintro _ ⟨y, _, x, hx, rfl⟩
          have hx' : (x : L) ∈ upperCentralSeries R L (β + 1) := by
            rw [← Order.succ_eq_add_one, hβ]
            exact hγ_mem n hx
          rw [mem_upperCentralSeries_add_one_iff] at hx'
          exact hx'.1 y.val
        · rw [LeftLeibnizIdeal.idealBracket_def, LeftLeibnizIdeal.idealSpan_le]
          rintro _ ⟨x, hx, y, _, rfl⟩
          have hx' : (x : L) ∈ upperCentralSeries R L (β + 1) := by
            rw [← Order.succ_eq_add_one, hβ]
            exact hγ_mem n hx
          rw [mem_upperCentralSeries_add_one_iff] at hx'
          exact hx'.2 y.val
      exact lt_of_le_of_lt (csInf_le' hle) (hβ ▸ Order.lt_succ β)
    · exfalso
      obtain ⟨F, hF⟩ := hfg n
      have hleF : ∀ x ∈ F, ∃ α < γ n, x.val ∈ upperCentralSeries R L α := fun x hxF ↦
        (mem_upperCentralSeries_limit_iff ho).mp
          (hγ_mem n (hF ▸ LeftLeibnizIdeal.subset_idealSpan hxF))
      choose αF hαFo hαFm using fun x : {x // x ∈ F} ↦ hleF x.val x.property
      have hsup_lt : F.attach.sup αF < γ n :=
        (Finset.sup_lt_iff ho.pos).mpr fun x _ ↦ hαFo x
      have hle_sup : twoSidedLowerCentralSeries R H n ≤ liftZ (F.attach.sup αF) := by
        rw [hF, LeftLeibnizIdeal.idealSpan_le]
        intro z hz
        exact upperCentralSeries_monotone
          (Finset.le_sup (f := αF) (Finset.mem_attach F ⟨z, Finset.mem_coe.mp hz⟩))
          (hαFm ⟨z, Finset.mem_coe.mp hz⟩)
      exact not_lt_of_ge (csInf_le' hle_sup) hsup_lt
  by_contra hnot
  exact (RelEmbedding.natGT γ
    (fun n ↦ (hstep n).resolve_left fun hbot ↦ hnot ⟨n, hbot⟩)).not_wellFounded wellFounded_lt

end LowerAndUpperCentral

section SimplicityAndSemisimplicity

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- A left Leibniz algebra is *simple* if it is nontrivial and has no proper nonzero two-sided
ideals. -/
def IsSimple : Prop :=
  Nontrivial L ∧ ∀ I : LeftLeibnizIdeal R L, I = ⊥ ∨ I = ⊤

/-- Definitional characterization of `IsSimple`. -/
theorem isSimple_def : IsSimple R L ↔ Nontrivial L ∧ ∀ I : LeftLeibnizIdeal R L, I = ⊥ ∨ I = ⊤ :=
  Iff.rfl

/-- A left Leibniz algebra is *semisimple* if its solvable radical coincides with its Leibniz
kernel ideal `Leib(L)`. -/
def IsSemisimple : Prop :=
  solvableRadical R L = leibnizKernelIdeal R L

/-- Definitional characterization of `IsSemisimple`. -/
theorem isSemisimple_def : IsSemisimple R L ↔ solvableRadical R L = leibnizKernelIdeal R L :=
  Iff.rfl

end SimplicityAndSemisimplicity

end LeftLeibnizAlgebra

namespace LeftLeibnizIdeal

section PrimeAndSemiprime

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- A proper two-sided ideal `P` is *prime* if `[I, J] ≤ P` implies `I ≤ P` or `J ≤ P` for all
two-sided ideals `I, J`. -/
def IsPrime (P : LeftLeibnizIdeal R L) : Prop :=
  P ≠ ⊤ ∧ ∀ I J : LeftLeibnizIdeal R L, idealBracket I J ≤ P → I ≤ P ∨ J ≤ P

/-- Definitional characterization of `LeftLeibnizIdeal.IsPrime`. -/
theorem isPrime_def (P : LeftLeibnizIdeal R L) :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ I J : LeftLeibnizIdeal R L, idealBracket I J ≤ P → I ≤ P ∨ J ≤ P :=
  Iff.rfl

/-- A proper two-sided ideal `Q` is *semiprime* if `[I, I] ≤ Q` implies `I ≤ Q` for every
two-sided ideal `I`. -/
def IsSemiprime (Q : LeftLeibnizIdeal R L) : Prop :=
  Q ≠ ⊤ ∧ ∀ I : LeftLeibnizIdeal R L, idealBracket I I ≤ Q → I ≤ Q

/-- Definitional characterization of `LeftLeibnizIdeal.IsSemiprime`. -/
theorem isSemiprime_def (Q : LeftLeibnizIdeal R L) :
    Q.IsSemiprime ↔ Q ≠ ⊤ ∧ ∀ I : LeftLeibnizIdeal R L, idealBracket I I ≤ Q → I ≤ Q :=
  Iff.rfl

/-- Every prime ideal is semiprime. -/
theorem IsPrime.isSemiprime {P : LeftLeibnizIdeal R L} (hP : P.IsPrime) : P.IsSemiprime :=
  ⟨hP.1, fun I hI ↦ (hP.2 I I hI).elim id id⟩

/-- A prime ideal `P` is a *minimal prime ideal over `H`* if `H ≤ P` and no strictly smaller
prime ideal contains `H`. -/
def IsMinimalPrimeOver (P H : LeftLeibnizIdeal R L) : Prop :=
  Minimal (fun Q : LeftLeibnizIdeal R L ↦ H ≤ Q ∧ Q.IsPrime) P

/-- Definitional characterization of `LeftLeibnizIdeal.IsMinimalPrimeOver`. -/
theorem isMinimalPrimeOver_def (P H : LeftLeibnizIdeal R L) :
    P.IsMinimalPrimeOver H ↔ Minimal (fun Q : LeftLeibnizIdeal R L ↦ H ≤ Q ∧ Q.IsPrime) P :=
  Iff.rfl

/-- Every prime ideal `Q` containing `H` contains a minimal prime ideal `P` over `H`
(via Zorn's lemma). -/
theorem exists_minimalPrimeOver_le {H Q : LeftLeibnizIdeal R L} (hHQ : H ≤ Q) (hQ : Q.IsPrime) :
    ∃ P : LeftLeibnizIdeal R L, P.IsMinimalPrimeOver H ∧ P ≤ Q := by
  let S : Set (LeftLeibnizIdeal R L) := {P : LeftLeibnizIdeal R L | H ≤ P ∧ P.IsPrime}
  obtain ⟨P, hPQ, hmin⟩ := zorn_ge_nonempty₀ S (by
    rintro c hcS hchain Y hYc
    refine ⟨sInf c, ⟨le_sInf fun Z hZc ↦ (hcS hZc).1, ?ne_top, ?prime⟩, fun Z hZc ↦ sInf_le hZc⟩
    case ne_top =>
      intro htop
      exact (hcS hYc).2.1 (top_unique (htop ▸ sInf_le hYc))
    case prime =>
      intro I J hIJ
      by_contra hnot
      push Not at hnot
      obtain ⟨hnotI, hnotJ⟩ := hnot
      have hexI : ∃ Z₁ ∈ c, ¬ I ≤ Z₁ := by
        by_contra hall; push Not at hall; exact hnotI (le_sInf hall)
      have hexJ : ∃ Z₂ ∈ c, ¬ J ≤ Z₂ := by
        by_contra hall; push Not at hall; exact hnotJ (le_sInf hall)
      obtain ⟨Z₁, hZ₁, hnZ₁⟩ := hexI
      obtain ⟨Z₂, hZ₂, hnZ₂⟩ := hexJ
      rcases hchain.total hZ₁ hZ₂ with h12 | h21
      · rcases (hcS hZ₂).2.2 I J (hIJ.trans (sInf_le hZ₂)) with hI2 | hJ2
        · exact hnZ₁ (hI2.trans h12)
        · exact hnZ₂ hJ2
      · rcases (hcS hZ₁).2.2 I J (hIJ.trans (sInf_le hZ₁)) with hI1 | hJ1
        · exact hnZ₁ hI1
        · exact hnZ₂ (hJ1.trans h21)) Q ⟨hHQ, hQ⟩
  exact ⟨P, hmin, hPQ⟩

end PrimeAndSemiprime

end LeftLeibnizIdeal

namespace LeftLeibnizAlgebra

section PrimeRadical

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- A left Leibniz algebra is *prime* if the zero ideal `⊥` is prime. -/
def IsPrimeAlgebra : Prop :=
  LeftLeibnizIdeal.IsPrime (⊥ : LeftLeibnizIdeal R L)

/-- Definitional characterization of `IsPrimeAlgebra`. -/
theorem isPrimeAlgebra_def :
    IsPrimeAlgebra R L ↔ LeftLeibnizIdeal.IsPrime (⊥ : LeftLeibnizIdeal R L) :=
  Iff.rfl

/-- A left Leibniz algebra is *semiprime* if the zero ideal `⊥` is semiprime. -/
def IsSemiprimeAlgebra : Prop :=
  LeftLeibnizIdeal.IsSemiprime (⊥ : LeftLeibnizIdeal R L)

/-- Definitional characterization of `IsSemiprimeAlgebra`. -/
theorem isSemiprimeAlgebra_def :
    IsSemiprimeAlgebra R L ↔ LeftLeibnizIdeal.IsSemiprime (⊥ : LeftLeibnizIdeal R L) :=
  Iff.rfl

/-- The *prime radical* of a two-sided ideal `H`, defined as the intersection of all prime
ideals containing `H`. -/
def primeRadicalOver (H : LeftLeibnizIdeal R L) : LeftLeibnizIdeal R L :=
  sInf {P : LeftLeibnizIdeal R L | H ≤ P ∧ P.IsPrime}

/-- Definitional characterization of `primeRadicalOver`. -/
theorem primeRadicalOver_def (H : LeftLeibnizIdeal R L) :
    primeRadicalOver R L H = sInf {P : LeftLeibnizIdeal R L | H ≤ P ∧ P.IsPrime} := by
  unfold primeRadicalOver; rfl

/-- The *prime radical* of a left Leibniz algebra `L`, defined as the intersection of all prime
ideals of `L`. -/
def primeRadical : LeftLeibnizIdeal R L :=
  primeRadicalOver R L ⊥

/-- Definitional characterization of `primeRadical`. -/
theorem primeRadical_def : primeRadical R L = primeRadicalOver R L ⊥ := by
  unfold primeRadical; rfl

variable {R L}

/-- `H` is contained in its prime radical `primeRadicalOver R L H`. -/
theorem le_primeRadicalOver (H : LeftLeibnizIdeal R L) : H ≤ primeRadicalOver R L H :=
  le_sInf fun _ hP ↦ hP.1

/-- `primeRadicalOver R L H` equals the intersection of all minimal prime ideals over `H`. -/
theorem primeRadicalOver_eq_sInf_minimal (H : LeftLeibnizIdeal R L) :
    primeRadicalOver R L H = sInf {P : LeftLeibnizIdeal R L | P.IsMinimalPrimeOver H} := by
  refine le_antisymm (le_sInf fun P hP ↦ sInf_le hP.1) (le_sInf ?_)
  rintro Q ⟨hHQ, hQ⟩
  obtain ⟨P, hPmin, hPQ⟩ := LeftLeibnizIdeal.exists_minimalPrimeOver_le hHQ hQ
  exact (sInf_le hPmin).trans hPQ

/-- Every solvable ideal `I` is contained in every prime ideal `P`. -/
theorem isSolvable_le_of_isPrime {I P : LeftLeibnizIdeal R L} (hI : IsSolvable R I)
    (hP : P.IsPrime) : I ≤ P := by
  rcases hI with ⟨k, hk⟩
  have hle_k : idealDerivedSeries I k ≤ P := by
    intro x hx
    obtain ⟨hxI, hx'⟩ := (mem_idealDerivedSeries_iff I k x).mp hx
    rw [hk, LeftLeibnizIdeal.mem_bot, Subtype.ext_iff] at hx'
    change x = 0 at hx'
    subst hx'
    exact zero_mem P
  clear hk
  induction k with
  | zero => exact hle_k
  | succ k ih =>
    apply ih
    rw [idealDerivedSeries_succ] at hle_k
    exact (hP.2 _ _ hle_k).elim id id

/-- The solvable radical is contained in the prime radical. -/
theorem solvableRadical_le_primeRadical :
    solvableRadical R L ≤ primeRadical R L :=
  sSup_le fun _ hI ↦ le_sInf fun _ ⟨_, hP⟩ ↦ isSolvable_le_of_isPrime hI hP

end PrimeRadical

end LeftLeibnizAlgebra
