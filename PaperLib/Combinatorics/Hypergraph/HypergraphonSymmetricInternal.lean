module

public import PaperLib.Combinatorics.Hypergraph.Hypergraphon
public import PaperLib.Combinatorics.Hypergraph.HypergraphonLoebSpace

import PaperLib.Combinatorics.HypergraphRegularity.ProductRemoval

/-!
# Permutation-Symmetric Finite-Level Tuple Sets and Dyadic Bit Families

This module develops the combinatorial and measure-theoretic infrastructure for
permutation-symmetric sets of finite `s`-tuples and their internal pullbacks on Loeb ultraproduct
spaces `LoebSpace n N` (`n m → ∞`):

1. **Symmetric finite-level tuple sets (`FullIdx`, `FullTuple`, `permFullTuple`, `IsSymmTupleSet`,
   `monoFin`, `symmFin`, `loebMeasure_real_symm_inter_eq`)**:
   symmetrizing finite-level `s`-tuple sets via strictly monotone representatives and decomposing
   real Loeb measures of intersections `internalSet (FullIdx s) A ∩ internalSet (FullIdx s) B`
   over permutations `σ : Equiv.Perm (Fin s)` using `(n m).descFactorial s / (n m)^s → 1`.
2. **Pullbacks along `s`-element subsets (`pullFinset`, `pullFinset_symm_eq_of_equiv`,
   `loebMeasure_real_pullFinset`, `lowerGen_mem_pullFinset`)**:
   pulling back `s`-tuple sets along `B : Finset (Fin N)` (`#B = s`) and representing generating
   cylinders `lowerGen n N B` of `loebLower n N B` as pullbacks of tuple sets whose permutation
   translates remain measurable in `loebLower n s (FullIdx s)`.
3. **Dyadic bit-approximation families (`SymmBitFamily`)**:
   packaging permutation-symmetric finite-level approximations `approx j l m` into `[0, 1]`-valued
   random variables `SymmBitFamily.toRV` measurable with respect to `loebSub n N B`.

## Main declarations

* `UniformHypergraphon.FullIdx`
* `UniformHypergraphon.card_fullIdx`
* `UniformHypergraphon.FullTuple`
* `UniformHypergraphon.permFullTuple`
* `UniformHypergraphon.IsSymmTupleSet`
* `UniformHypergraphon.monoFin`
* `UniformHypergraphon.symmFin`
* `UniformHypergraphon.isSymmTupleSet_symmFin`
* `UniformHypergraphon.symmFin_inter_monoFin`
* `UniformHypergraphon.loebMeasure_real_symm_inter_eq`
* `UniformHypergraphon.pullFinset`
* `UniformHypergraphon.pullFinset_symm_eq_of_equiv`
* `UniformHypergraphon.loebMeasure_real_pullFinset`
* `UniformHypergraphon.SymmBitFamily`
* `UniformHypergraphon.SymmBitFamily.bitEvent`
* `UniformHypergraphon.SymmBitFamily.toRV`
* `UniformHypergraphon.SymmBitFamily.measurableSet_bitEvent`
* `UniformHypergraphon.summable_two_pow_inv`
* `UniformHypergraphon.summable_bit_series`
* `UniformHypergraphon.measurable_of_tendsto_real_sub`
* `UniformHypergraphon.SymmBitFamily.measurable_toRV`
* `UniformHypergraphon.SymmBitFamily.toRV_mem_Icc`
* `UniformHypergraphon.lowerGen`
* `UniformHypergraphon.isPiSystem_lowerGen`
* `UniformHypergraphon.generateFrom_lowerGen_eq_loebLower`
* `UniformHypergraphon.lowerGen_mem_pullFinset`

## References

* Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem*, arXiv:2302.08123
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Finset Set TauCeti TauCeti.UniformHypergraph
open scoped Topology ENNReal NNReal

namespace UniformHypergraphon

open PaperLib.UniformHypergraphon

/-! ### Symmetric finite-level tuple sets and Loeb measure decomposition -/

section SymmetricTuples

private lemma tendsto_descFactorial_div_pow_atTop (r : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.descFactorial r : ℝ) / ((n : ℝ) ^ r)) atTop (𝓝 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hmul : Tendsto (fun n : ℕ ↦ ((n.descFactorial r : ℝ) / ((n : ℝ) ^ r)) *
        (1 - (r : ℝ) / (n : ℝ))) atTop (𝓝 (1 * (1 - 0))) :=
      ih.mul (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
    simp only [mul_one, sub_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (r + 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : r ≤ n), pow_succ]
    field_simp [hn_pos.ne']

/-- The full coordinate index set `Finset.univ : Finset (Fin s)`. -/
abbrev FullIdx (s : ℕ) : Finset (Fin s) := Finset.univ

lemma FullIdx_def (s : ℕ) : FullIdx s = Finset.univ := rfl

/-- Cardinality of `FullIdx s`. -/
lemma card_fullIdx (s : ℕ) : #(FullIdx s) = s :=
  Finset.card_univ.trans (Fintype.card_fin s)

/-- Ordered `s`-tuples in `Fin N` indexed by `FullIdx s`. -/
abbrev FullTuple (N s : ℕ) : Type := FullIdx s → Fin N

/-- Right action of `σ : Equiv.Perm (Fin s)` on `FullTuple N s` by coordinate permutation. -/
def permFullTuple {N s : ℕ} (σ : Equiv.Perm (Fin s)) (u : FullTuple N s) :
    FullTuple N s :=
  fun i ↦ u ⟨σ i.val, Finset.mem_univ _⟩

@[simp]
lemma permFullTuple_apply {N s : ℕ} (σ : Equiv.Perm (Fin s)) (u : FullTuple N s)
    (i : FullIdx s) :
    permFullTuple σ u i = u ⟨σ i.val, Finset.mem_univ _⟩ := rfl

/-- Permutation-invariance predicate for a sequence of finite-level `s`-tuple sets. -/
def IsSymmTupleSet {n : ℕ → ℕ} {s : ℕ} (C : ∀ m, Finset (FullTuple (n m) s)) : Prop :=
  ∀ m (σ : Equiv.Perm (Fin s)) (u : FullTuple (n m) s), permFullTuple σ u ∈ C m ↔ u ∈ C m

/-- Strictly increasing `s`-tuples in `Fin N`. -/
def monoFin (N s : ℕ) : Finset (FullTuple N s) :=
  Finset.univ.filter fun u : FullTuple N s ↦
    StrictMono (fun i : Fin s ↦ u ⟨i, Finset.mem_univ i⟩)

@[simp]
lemma mem_monoFin_iff {N s : ℕ} (u : FullTuple N s) :
    u ∈ monoFin N s ↔ StrictMono (fun i : Fin s ↦ u ⟨i, Finset.mem_univ i⟩) := by
  simp [monoFin]

private def injFin (N s : ℕ) : Finset (FullTuple N s) :=
  Finset.univ.filter fun u : FullTuple N s ↦ Function.Injective u

/-- Symmetrization of `C m` obtained by closing `monoFin (n m) s ∩ C m` under
`Equiv.Perm (Fin s)`. -/
def symmFin {n : ℕ → ℕ} {s : ℕ} (C : ∀ m, Finset (FullTuple (n m) s)) (m : ℕ) :
    Finset (FullTuple (n m) s) :=
  Finset.univ.filter fun u : FullTuple (n m) s ↦
    ∃ σ : Equiv.Perm (Fin s), permFullTuple σ u ∈ monoFin (n m) s ∩ C m

@[simp]
lemma mem_symmFin_iff {n : ℕ → ℕ} {s : ℕ} (C : ∀ m, Finset (FullTuple (n m) s))
    (m : ℕ) (u : FullTuple (n m) s) :
    u ∈ symmFin C m ↔ ∃ σ : Equiv.Perm (Fin s), permFullTuple σ u ∈ monoFin (n m) s ∩ C m := by
  simp [symmFin]

/-- `symmFin C` is permutation-invariant. -/
lemma isSymmTupleSet_symmFin {n : ℕ → ℕ} {s : ℕ}
    (C : ∀ m, Finset (FullTuple (n m) s)) : IsSymmTupleSet (symmFin C) := by
  intro m τ u; simp only [symmFin, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨τ * σ, ?_⟩, fun ⟨σ, hσ⟩ ↦ ⟨τ⁻¹ * σ, ?_⟩⟩
  · have hEq : permFullTuple (τ * σ) u = permFullTuple σ (permFullTuple τ u) := by
      ext i; simp [permFullTuple]
    rwa [hEq]
  · have hEq : permFullTuple (τ⁻¹ * σ) (permFullTuple τ u) = permFullTuple σ u := by
      ext i; simp [permFullTuple]
    rwa [hEq]

private lemma strictMono_comp_perm_eq_refl {α : Type*} [Preorder α] {s : ℕ}
    {f : Fin s → α} (hf : StrictMono f) {σ : Equiv.Perm (Fin s)} (hσ : StrictMono (f ∘ σ)) :
    σ = Equiv.refl (Fin s) := by
  have hσ_mono : StrictMono σ := fun a b hab ↦ hf.lt_iff_lt.mp (hσ hab)
  have hinv_mono : StrictMono ⇑σ⁻¹ := fun a b hab ↦ by
    have h1 : f (σ (σ⁻¹ a)) < f (σ (σ⁻¹ b)) := by
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]; exact hf hab
    exact hσ.lt_iff_lt.mp h1
  refine Equiv.ext fun i ↦ le_antisymm ?_ (hσ_mono.id_le i)
  have h1 : σ (id i) ≤ σ (σ⁻¹ i) := hσ_mono.monotone (hinv_mono.id_le i)
  simpa using h1

/-- On strictly increasing tuples, `symmFin C m` agrees with `C m`. -/
lemma symmFin_inter_monoFin {n : ℕ → ℕ} {s : ℕ}
    (C : ∀ m, Finset (FullTuple (n m) s)) (m : ℕ) :
    symmFin C m ∩ monoFin (n m) s = C m ∩ monoFin (n m) s := by
  ext u; simp only [Finset.mem_inter, symmFin, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨σ, hσ_mono, hσ_C⟩, hu_mono⟩ ↦ ?_,
    fun ⟨hu_C, hu_mono⟩ ↦ ⟨⟨Equiv.refl (Fin s), hu_mono, hu_C⟩, hu_mono⟩⟩
  have hσ_eq := strictMono_comp_perm_eq_refl
    (Finset.mem_filter.mp hu_mono).2 (Finset.mem_filter.mp hσ_mono).2
  subst hσ_eq; exact ⟨hσ_C, hu_mono⟩

private lemma card_perm_inter_injFin {N s : ℕ} (A B : Finset (FullTuple N s))
    (hA : ∀ (σ : Equiv.Perm (Fin s)) (u : FullTuple N s), permFullTuple σ u ∈ A ↔ u ∈ A) :
    #(A ∩ B ∩ injFin N s) =
      ∑ σ : Equiv.Perm (Fin s),
        #(A ∩ (Finset.univ.filter fun v ↦ permFullTuple σ v ∈ B) ∩ monoFin N s) := by
  classical
  let big : Finset (Equiv.Perm (Fin s) × FullTuple N s) :=
    Finset.univ.filter fun p ↦
      p.2 ∈ A ∩ (Finset.univ.filter fun v ↦ permFullTuple p.1 v ∈ B) ∩ monoFin N s
  have hbij : #big = #(A ∩ B ∩ injFin N s) := by
    refine Finset.card_bij
      (fun (p : Equiv.Perm (Fin s) × FullTuple N s) _ ↦ permFullTuple p.1 p.2)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun u hu ↦ ?_)
    · simp only [big, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
        injFin, monoFin] at hp ⊢
      exact ⟨⟨(hA p.1 p.2).mpr hp.1.1, hp.1.2⟩,
        fun a b hab ↦ Subtype.ext (p.1.injective (hp.2.injective hab))⟩
    · simp only [big, monoFin, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter] at hp₁ hp₂
      have hrel : permFullTuple (p₁.1 * p₂.1⁻¹) p₁.2 = p₂.2 := by
        funext i; have h' := congrFun hEq ⟨p₂.1⁻¹ i.val, Finset.mem_univ _⟩
        dsimp only [permFullTuple, Equiv.Perm.coe_mul, Function.comp_apply] at h' ⊢
        have hidx : (⟨p₂.1 (p₂.1⁻¹ i.val), Finset.mem_univ _⟩ : FullIdx s) = i :=
          Subtype.ext (p₂.1.apply_symm_apply i.val)
        rwa [hidx] at h'
      have hperm_str :
          StrictMono ((fun i : Fin s ↦ p₁.2 ⟨i, Finset.mem_univ i⟩) ∘ (p₁.1 * p₂.1⁻¹)) := by
        convert hp₂.2 using 1; funext i; exact congrFun hrel ⟨i, Finset.mem_univ i⟩
      have h1_eq : p₁.1 = p₂.1 :=
        mul_inv_eq_one.mp (strictMono_comp_perm_eq_refl hp₁.2 hperm_str)
      have h2_eq : p₁.2 = p₂.2 := by
        rw [h1_eq, mul_inv_cancel] at hrel; funext i; exact congrFun hrel i
      exact Prod.ext h1_eq h2_eq
    · simp only [Finset.mem_inter, injFin, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      let img : Finset (Fin N) := Finset.univ.image u
      let eOrd : Fin s ≃o img :=
        img.orderIsoOfFin (by simp [img, Finset.card_image_of_injective _ hu.2])
      let eRange : FullIdx s ≃ img :=
        { toFun := fun i ↦ ⟨u i, Finset.mem_image_of_mem u (Finset.mem_univ i)⟩
          invFun := fun y ↦ Classical.choose (Finset.mem_image.mp y.property)
          left_inv := fun i ↦ hu.2 (Classical.choose_spec
            (Finset.mem_image.mp (Finset.mem_image_of_mem u (Finset.mem_univ i)))).2
          right_inv := fun y ↦ Subtype.ext (Classical.choose_spec
              (Finset.mem_image.mp y.property)).2 }
      let eFin : Fin s ≃ FullIdx s :=
        { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩, invFun := fun i ↦ i.val,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      let τ : Equiv.Perm (Fin s) := eOrd.toEquiv.trans (eFin.trans eRange).symm
      let v : FullTuple N s := permFullTuple τ u
      have hv_mono : v ∈ monoFin N s := by
        simp only [monoFin, Finset.mem_filter, Finset.mem_univ, true_and]
        intro a b hab
        have hval : ∀ i : Fin s, v (eFin i) = (eOrd i).val := fun i ↦
          congrArg Subtype.val ((eFin.trans eRange).apply_symm_apply (eOrd i))
        change v (eFin a) < v (eFin b); rw [hval a, hval b]; exact eOrd.strictMono hab
      have hv_back : permFullTuple τ⁻¹ v = u := by funext i; simp [v, permFullTuple]
      refine ⟨(τ⁻¹, v), ?_, hv_back⟩
      simp only [big, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
      refine ⟨⟨(hA τ u).mpr hu.1.1, ?_⟩, hv_mono⟩
      rw [hv_back]; exact hu.1.2
  rw [← hbij, Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  refine Finset.card_bij (fun (p : Equiv.Perm (Fin s) × FullTuple N s) _ ↦ p.2)
    (fun p hp ↦ by
      have hp' := Finset.mem_filter.mp hp; have hp2 : p.1 = σ := hp'.2; subst hp2
      exact (Finset.mem_filter.mp hp'.1).2)
    (fun p₁ hp₁ p₂ hp₂ hEq ↦ Prod.ext
      ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) hEq)
    (fun v hv ↦ ⟨(σ, v), Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩, rfl⟩)

/-- Decomposition of the real Loeb measure of
`internalSet (FullIdx s) A ∩ internalSet (FullIdx s) B` for a permutation-symmetric `A` into a
sum over `σ : Equiv.Perm (Fin s)` on monotone tuples. -/
lemma loebMeasure_real_symm_inter_eq {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    (hgrow : Tendsto n atTop atTop) {s : ℕ}
    (A B : ∀ m, Finset (FullTuple (n m) s)) (hA : IsSymmTupleSet A) :
    (loebMeasure n hn s).real (internalSet (FullIdx s) A ∩ internalSet (FullIdx s) B) =
      ∑ σ : Equiv.Perm (Fin s),
        (loebMeasure n hn s).real
          (internalSet (FullIdx s) (fun m ↦ A m ∩ monoFin (n m) s) ∩
            internalSet (FullIdx s)
              (fun m ↦ Finset.univ.filter fun v ↦ permFullTuple σ v ∈ B m)) := by
  rw [internalSet_inter, loebMeasure_real_internalSet]
  have hcard_inj : ∀ m, #(injFin (n m) s) = (n m).descFactorial s := fun m ↦ by
    have hcard_emb : Fintype.card (FullIdx s ↪ Fin (n m)) = (n m).descFactorial s := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, card_fullIdx s]
    rw [← hcard_emb, ← Finset.card_univ]
    refine Finset.card_bij (fun u hu ↦ (⟨u, (Finset.mem_filter.mp hu).2⟩ : FullIdx s ↪ Fin (n m)))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg DFunLike.coe h)
      (fun φ _ ↦ ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.injective⟩, rfl⟩)
  have hdiff_tend : Tendsto (fun m ↦ (#(A m ∩ B m) : ℝ) / (n m : ℝ) ^ #(FullIdx s) -
      (#(A m ∩ B m ∩ injFin (n m) s) : ℝ) / (n m : ℝ) ^ #(FullIdx s))
      (freeUltrafilter : Filter ℕ) (𝓝 0) := by
    have hbound : ∀ m, |(#(A m ∩ B m) : ℝ) / (n m : ℝ) ^ #(FullIdx s) -
        (#(A m ∩ B m ∩ injFin (n m) s) : ℝ) / (n m : ℝ) ^ #(FullIdx s)| ≤
        1 - ((n m).descFactorial s : ℝ) / (n m : ℝ) ^ s := fun m ↦ by
      have hpos : (0 : ℝ) < (n m : ℝ) ^ s := by have := hn m; positivity
      rw [card_fullIdx s, ← sub_div]
      have hsplit : #(A m ∩ B m) =
          #(A m ∩ B m ∩ injFin (n m) s) + #(SDiff.sdiff (A m ∩ B m) (injFin (n m) s)) :=
        (Finset.card_inter_add_card_sdiff _ _).symm
      have hsub_nn : 0 ≤ (#(A m ∩ B m) : ℝ) - (#(A m ∩ B m ∩ injFin (n m) s) : ℝ) := by
        rw [hsplit, Nat.cast_add]; linarith
      rw [abs_of_nonneg (div_nonneg hsub_nn hpos.le), div_le_iff₀ hpos]
      have hsdiff_le : #(SDiff.sdiff (A m ∩ B m) (injFin (n m) s)) ≤
          (n m) ^ s - (n m).descFactorial s := by
        refine (Finset.card_le_card (Finset.sdiff_subset_sdiff
          (Finset.subset_univ _) Finset.Subset.rfl)).trans_eq ?_
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_fullIdx s, hcard_inj m]
      have hreal_sdiff : (#(SDiff.sdiff (A m ∩ B m) (injFin (n m) s)) : ℝ) ≤
          (n m : ℝ) ^ s - ((n m).descFactorial s : ℝ) := by
        have h1 : (#(SDiff.sdiff (A m ∩ B m) (injFin (n m) s)) : ℝ) ≤
            ((n m) ^ s - (n m).descFactorial s : ℕ) := by exact_mod_cast hsdiff_le
        rwa [Nat.cast_sub (Nat.descFactorial_le_pow _ _), Nat.cast_pow] at h1
      have heq_sub : (#(A m ∩ B m) : ℝ) - (#(A m ∩ B m ∩ injFin (n m) s) : ℝ) =
          (#(SDiff.sdiff (A m ∩ B m) (injFin (n m) s)) : ℝ) := by rw [hsplit, Nat.cast_add]; ring
      rw [heq_sub]
      calc (#(SDiff.sdiff (A m ∩ B m) (injFin (n m) s)) : ℝ)
          ≤ (n m : ℝ) ^ s - ((n m).descFactorial s : ℝ) := hreal_sdiff
        _ = (1 - ((n m).descFactorial s : ℝ) / (n m : ℝ) ^ s) * (n m : ℝ) ^ s := by
            field_simp [hpos.ne']
    have htend0 : Tendsto (fun m ↦ 1 - ((n m).descFactorial s : ℝ) / (n m : ℝ) ^ s)
        (freeUltrafilter : Filter ℕ) (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ 1 - (N.descFactorial s : ℝ) / (N : ℝ) ^ s)
          atTop (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub (tendsto_descFactorial_div_pow_atTop s)
      rw [sub_self] at h1; exact (h1.comp hgrow).mono_left freeUltrafilter_le_atTop
    exact squeeze_zero_norm'
      (Eventually.of_forall fun m ↦ by rw [Real.norm_eq_abs]; exact hbound m) htend0
  have h1 := (tendsto_ultraLim_of_bdd (Eventually.of_forall fun m ↦
    density_mem_Icc (hn m) (FullIdx s) (A m ∩ B m))).1
  have h2 := (tendsto_ultraLim_of_bdd (Eventually.of_forall fun m ↦
    density_mem_Icc (hn m) (FullIdx s) (A m ∩ B m ∩ injFin (n m) s))).1
  have hlim_eq : ultraLim (fun m ↦ (#(A m ∩ B m) : ℝ) / (n m : ℝ) ^ #(FullIdx s)) =
      ultraLim (fun m ↦ (#(A m ∩ B m ∩ injFin (n m) s) : ℝ) / (n m : ℝ) ^ #(FullIdx s)) := by
    have := tendsto_nhds_unique (h1.sub h2) hdiff_tend; linarith
  rw [hlim_eq]
  have hcongr : ∀ m, (#(A m ∩ B m ∩ injFin (n m) s) : ℝ) / (n m : ℝ) ^ #(FullIdx s) =
      ∑ σ : Equiv.Perm (Fin s),
        (#(A m ∩ monoFin (n m) s ∩
          (Finset.univ.filter fun v ↦ permFullTuple σ v ∈ B m)) : ℝ) /
          (n m : ℝ) ^ #(FullIdx s) := fun m ↦ by
    rw [card_perm_inter_injFin (A m) (B m) (hA m), Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 3; ext v; simp only [Finset.mem_inter]; tauto
  simp_rw [hcongr]
  rw [ultraLim_sum Finset.univ fun σ _ ↦ Eventually.of_forall fun m ↦
    density_mem_Icc (hn m) (FullIdx s) _]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [internalSet_inter, loebMeasure_real_internalSet]

end SymmetricTuples

/-! ### Pullbacks along `s`-element subsets, bit families, and lower generators -/

section PullbacksAndBitFamilies

/-- Pullback of a set of `s`-tuples along a canonical enumeration of `B : Finset (Fin N)`. -/
noncomputable def pullFinset {M N s : ℕ} {B : Finset (Fin N)} (hB : #B = s)
    (A : Finset (FullTuple M s)) : Finset (B → Fin M) :=
  let φ : Fin s ≃ B := (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hB)).symm
  Finset.univ.filter fun v : B → Fin M ↦ (fun i : FullIdx s ↦ v (φ i.val)) ∈ A

@[simp]
lemma mem_pullFinset_iff {M N s : ℕ} {B : Finset (Fin N)} (hB : #B = s)
    (A : Finset (FullTuple M s)) (v : B → Fin M) :
    v ∈ pullFinset hB A ↔
      (fun i : FullIdx s ↦
        v ((Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hB)).symm i.val)) ∈ A := by
  simp [pullFinset]

private lemma card_pullFinset {M N s : ℕ} {B : Finset (Fin N)} (hB : #B = s)
    (A : Finset (FullTuple M s)) : #(pullFinset hB A) = #A := by
  classical
  let φ : Fin s ≃ B := (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hB)).symm
  dsimp only [pullFinset]
  refine Finset.card_bij (fun (v : B → Fin M) _ (i : FullIdx s) ↦ v (φ i.val))
    (fun v hv ↦ (Finset.mem_filter.mp hv).2)
    (fun _ _ _ _ hEq ↦ funext fun b ↦ by simpa using congrFun hEq ⟨φ.symm b, Finset.mem_univ _⟩)
    (fun u hu ↦ ⟨fun b ↦ u ⟨φ.symm b, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hu using 1; ext i; simp [φ]⟩,
      by ext i; simp⟩)

/-- For a permutation-symmetric tuple set `C`, `pullFinset hB (C m)` is independent of the choice
of bijection `ψ : Fin s ≃ B`. -/
lemma pullFinset_symm_eq_of_equiv {n : ℕ → ℕ} {N s : ℕ} {B : Finset (Fin N)}
    (hB : #B = s) {C : ∀ m, Finset (FullTuple (n m) s)} (hC : IsSymmTupleSet C)
    (ψ : Fin s ≃ B) (m : ℕ) :
    pullFinset hB (C m) =
      Finset.univ.filter fun v : B → Fin (n m) ↦ (fun i : FullIdx s ↦ v (ψ i.val)) ∈ C m := by
  let φ : Fin s ≃ B := (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hB)).symm
  ext v; simp only [pullFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  have heq : (fun i : FullIdx s ↦ v (ψ i.val)) =
      permFullTuple (ψ.trans φ.symm) (fun i : FullIdx s ↦ v (φ i.val)) := by
    ext i; simp [permFullTuple]
  rw [heq, hC m (ψ.trans φ.symm)]

/-- Pulling back a tuple set along `B` preserves its real Loeb measure. -/
lemma loebMeasure_real_pullFinset {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {N s : ℕ}
    {B : Finset (Fin N)} (hB : #B = s) (C : ∀ m, Finset (FullTuple (n m) s)) :
    (loebMeasure n hn N).real (internalSet B (fun m ↦ pullFinset hB (C m))) =
      (loebMeasure n hn s).real (internalSet (FullIdx s) C) := by
  rw [loebMeasure_real_internalSet, loebMeasure_real_internalSet]
  congr 1; funext m; rw [card_pullFinset hB (C m), hB, card_fullIdx s]

/-- A permutation-symmetric dyadic bit-approximation family on `s`-tuples. -/
structure SymmBitFamily (n : ℕ → ℕ) (s : ℕ) where
  /-- Finite-level `s`-tuple approximations `approx j l m` for the `j`-th binary digit. -/
  approx : ℕ → ℕ → ∀ m, Finset (FullTuple (n m) s)
  /-- Permutation invariance of `approx j l` under `Equiv.Perm (Fin s)`. -/
  symm : ∀ j l, IsSymmTupleSet (approx j l)

/-- The `j`-th binary-digit event on `LoebSpace n N` induced by `β : SymmBitFamily n s` along
an `s`-element subset `B ⊆ Fin N`. -/
noncomputable def SymmBitFamily.bitEvent {n : ℕ → ℕ} {s : ℕ} (β : SymmBitFamily n s)
    {N : ℕ} {B : Finset (Fin N)} (hB : #B = s) (j : ℕ) : Set (LoebSpace n N) :=
  ⋂ L : ℕ, ⋃ l : ℕ, ⋃ (_ : L ≤ l), internalSet B (fun m ↦ pullFinset hB (β.approx j l m))

lemma SymmBitFamily.bitEvent_def {n : ℕ → ℕ} {s : ℕ} (β : SymmBitFamily n s)
    {N : ℕ} {B : Finset (Fin N)} (hB : #B = s) (j : ℕ) :
    β.bitEvent hB j =
      ⋂ L : ℕ, ⋃ l : ℕ, ⋃ (_ : L ≤ l),
        internalSet B (fun m ↦ pullFinset hB (β.approx j l m)) := rfl

/-- The `[0, 1]`-valued random variable on `LoebSpace n N` assembled from the binary digits
`β.bitEvent hB j`. -/
noncomputable def SymmBitFamily.toRV {n : ℕ → ℕ} {s : ℕ} (β : SymmBitFamily n s)
    {N : ℕ} {B : Finset (Fin N)} (hB : #B = s) (z : LoebSpace n N) : ℝ :=
  ∑' j : ℕ, (2⁻¹ : ℝ) ^ (j + 1) * (β.bitEvent hB j).indicator (1 : LoebSpace n N → ℝ) z

@[simp]
lemma SymmBitFamily.toRV_apply {n : ℕ → ℕ} {s : ℕ} (β : SymmBitFamily n s)
    {N : ℕ} {B : Finset (Fin N)} (hB : #B = s) (z : LoebSpace n N) :
    β.toRV hB z =
      ∑' j : ℕ, (2⁻¹ : ℝ) ^ (j + 1) * (β.bitEvent hB j).indicator (1 : LoebSpace n N → ℝ) z := rfl

/-- Measurability of `β.bitEvent hB j` with respect to `loebSub n N B`. -/
lemma SymmBitFamily.measurableSet_bitEvent {n : ℕ → ℕ} {s : ℕ} (β : SymmBitFamily n s)
    {N : ℕ} {B : Finset (Fin N)} (hB : #B = s) (j : ℕ) :
    MeasurableSet[loebSub n N B] (β.bitEvent hB j) :=
  MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_loebSub_internalSet B _

/-- Summability of `∑' j, 2⁻¹ ^ (j + 1)`. -/
lemma summable_two_pow_inv : Summable (fun j : ℕ ↦ (2⁻¹ : ℝ) ^ (j + 1)) := by
  simpa only [← pow_succ'] using
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)).mul_left (2⁻¹ : ℝ)

/-- Summability of a dyadic binary expansion `∑' j, 2⁻¹ ^ (j + 1) * if p j then 1 else 0`. -/
lemma summable_bit_series (p : ℕ → Prop) [DecidablePred p] :
    Summable (fun j : ℕ ↦ (2⁻¹ : ℝ) ^ (j + 1) * if p j then (1 : ℝ) else 0) :=
  Summable.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
    (fun j ↦ by split_ifs <;> simp) summable_two_pow_inv

/-- Pointwise limit of measurable real-valued functions on an explicit `MeasurableSpace` is
measurable. -/
lemma measurable_of_tendsto_real_sub {α : Type*} (mα : MeasurableSpace α)
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, Measurable[mα] (f n))
    (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) : Measurable[mα] g :=
  @measurable_of_tendsto_metrizable α ℝ mα _ _ _ _ f g hf (tendsto_pi_nhds.mpr hlim)

/-- Measurability of `β.toRV hB` with respect to `loebSub n N B`. -/
lemma SymmBitFamily.measurable_toRV {n : ℕ → ℕ} {s : ℕ} (β : SymmBitFamily n s)
    {N : ℕ} {B : Finset (Fin N)} (hB : #B = s) :
    Measurable[loebSub n N B] (β.toRV hB) := by
  classical
  refine measurable_of_tendsto_real_sub (loebSub n N B)
    (f := fun K z ↦ ∑ j ∈ Finset.range K,
      (2⁻¹ : ℝ) ^ (j + 1) * (β.bitEvent hB j).indicator (1 : LoebSpace n N → ℝ) z)
    (fun K ↦ Finset.measurable_sum (Finset.range K) fun j _ ↦
      measurable_const.mul (measurable_const.indicator (β.measurableSet_bitEvent hB j)))
    fun z ↦ ?_
  have htsum_eq : (∑' j : ℕ, (2⁻¹ : ℝ) ^ (j + 1) * if z ∈ β.bitEvent hB j then (1 : ℝ) else 0) =
      β.toRV hB z := tsum_congr fun j ↦ by by_cases h : z ∈ β.bitEvent hB j <;> simp [h]
  rw [← htsum_eq]
  convert (summable_bit_series (fun j ↦ z ∈ β.bitEvent hB j)).hasSum.tendsto_sum_nat using 1
  ext K; refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases h : z ∈ β.bitEvent hB j <;> simp [h]

/-- `β.toRV hB z` always lies in `[0, 1]`. -/
lemma SymmBitFamily.toRV_mem_Icc {n : ℕ → ℕ} {s : ℕ} (β : SymmBitFamily n s)
    {N : ℕ} {B : Finset (Fin N)} (hB : #B = s) (z : LoebSpace n N) :
    β.toRV hB z ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hsumm : Summable (fun j : ℕ ↦ (2⁻¹ : ℝ) ^ (j + 1) *
      (β.bitEvent hB j).indicator (1 : LoebSpace n N → ℝ) z) := by
    convert summable_bit_series (fun j ↦ z ∈ β.bitEvent hB j) using 2 with j
    by_cases h : z ∈ β.bitEvent hB j <;> simp [h]
  refine ⟨tsum_nonneg fun j ↦ by by_cases h : z ∈ β.bitEvent hB j <;> simp [h], ?_⟩
  calc β.toRV hB z ≤ ∑' j : ℕ, (2⁻¹ : ℝ) ^ (j + 1) :=
        hsumm.tsum_le_tsum (fun j ↦ by by_cases h : z ∈ β.bitEvent hB j <;> simp [h])
          summable_two_pow_inv
    _ = (2⁻¹ : ℝ) * ∑' j : ℕ, (2⁻¹ : ℝ) ^ j := by simp_rw [pow_succ']; exact tsum_mul_left
    _ = (2⁻¹ : ℝ) * (1 - (2⁻¹ : ℝ))⁻¹ := by
        rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    _ = 1 := by norm_num

/-- Generating cylinder family for the lower σ-algebra `loebLower n k S`. -/
def lowerGen (n : ℕ → ℕ) (k : ℕ) (S : Finset (Fin k)) : Set (Set (LoebSpace n k)) :=
  {E | ∃ B : ∀ T : S.ssubsets, ∀ m, Finset (T.val → Fin (n m)),
    E = ⋂ T : S.ssubsets, internalSet T.val (B T)}

/-- `lowerGen n k S` is a π-system. -/
lemma isPiSystem_lowerGen (n : ℕ → ℕ) (k : ℕ) (S : Finset (Fin k)) :
    IsPiSystem (lowerGen n k S) := by
  rintro _ ⟨B₁, rfl⟩ _ ⟨B₂, rfl⟩ _
  refine ⟨fun T m ↦ B₁ T m ∩ B₂ T m, ?_⟩
  simp_rw [show ∀ T : S.ssubsets, internalSet T.val (fun m ↦ B₁ T m ∩ B₂ T m) =
    internalSet T.val (B₁ T) ∩ internalSet T.val (B₂ T) from fun T ↦ (internalSet_inter _ _ _).symm]
  ext x; simp only [Set.mem_inter_iff, Set.mem_iInter]
  exact ⟨fun ⟨h1, h2⟩ T ↦ ⟨h1 T, h2 T⟩, fun h ↦ ⟨fun T ↦ (h T).1, fun T ↦ (h T).2⟩⟩

/-- `lowerGen n k S` generates `loebLower n k S`. -/
lemma generateFrom_lowerGen_eq_loebLower (n : ℕ → ℕ) (k : ℕ) (S : Finset (Fin k)) :
    MeasurableSpace.generateFrom (lowerGen n k S) = loebLower n k S := by
  classical
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro _ ⟨B, rfl⟩
    exact MeasurableSet.iInter fun T ↦
      loebSub_le_loebLower (Finset.mem_ssubsets.mp T.property) _
          (measurableSet_loebSub_internalSet _ _)
  · rw [loebLower_eq]; refine iSup₂_le fun T₀ hT₀ ↦ ?_
    rw [loebSub_eq]; refine MeasurableSpace.generateFrom_le fun E hE ↦ ?_
    rcases mem_internalAlgebra_iff.mp hE with ⟨C₀, rfl⟩
    let B : ∀ T : S.ssubsets, ∀ m, Finset (T.val → Fin (n m)) := fun T ↦
      if h : T.val = T₀ then h ▸ C₀ else fun _ ↦ Finset.univ
    refine MeasurableSpace.measurableSet_generateFrom ⟨B, ?_⟩
    ext x; simp only [Set.mem_iInter, B]
    refine ⟨fun hx T ↦ ?_, fun h ↦ by simpa using h ⟨T₀, hT₀⟩⟩
    by_cases h : T.val = T₀
    · subst h; simpa using hx
    · simp [h]

/-- Every cylinder `E ∈ lowerGen n N B` (`#B = s`) is a pullback `pullFinset hB C` whose
permutation translates are measurable in `loebLower n s (FullIdx s)`. -/
lemma lowerGen_mem_pullFinset {n : ℕ → ℕ} {N s : ℕ} {B : Finset (Fin N)} (hB : #B = s)
    {E : Set (LoebSpace n N)} (hE : E ∈ lowerGen n N B) :
    ∃ C : ∀ m, Finset (FullTuple (n m) s),
      E = internalSet B (fun m ↦ pullFinset hB (C m)) ∧
      ∀ σ : Equiv.Perm (Fin s),
        MeasurableSet[loebLower n s (FullIdx s)]
          (internalSet (FullIdx s)
            (fun m ↦ Finset.univ.filter fun v ↦ permFullTuple σ v ∈ C m)) := by
  classical
  rcases hE with ⟨D, rfl⟩
  let φ : Fin s ≃ B := (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hB)).symm
  have hSub : ∀ T : B.ssubsets, T.val ⊆ B := fun T ↦ (Finset.mem_ssubsets.mp T.property).subset
  obtain ⟨C_B, hCB_eq, hCB_mem⟩ :=
    biInter_internalSet_eq_sub (Finset.univ : Finset B.ssubsets) B
      (fun T : B.ssubsets ↦ T.val) (fun T _ ↦ hSub T) D
  let mapT : B.ssubsets → Finset (Fin s) := fun T ↦
    T.val.attach.image fun i : T.val ↦ φ.symm ⟨i.val, hSub T i.property⟩
  have hmapT_lt : ∀ T : B.ssubsets, #(mapT T) < s := fun T ↦ by
    have h1 : #(mapT T) ≤ #T.val :=
      (Finset.card_image_le (f := fun i : T.val ↦ φ.symm ⟨i.val, hSub T i.property⟩)).trans_eq
        (Finset.card_attach (s := T.val))
    have h2 : #T.val < s := hB ▸ Finset.card_lt_card (Finset.mem_ssubsets.mp T.property)
    omega
  let D' : ∀ T : B.ssubsets, ∀ m, Finset (mapT T → Fin (n m)) := fun T m ↦
    Finset.univ.filter fun w : mapT T → Fin (n m) ↦
      (fun i : T.val ↦ w ⟨φ.symm ⟨i.val, hSub T i.property⟩,
        Finset.mem_image.mpr ⟨⟨i.val, i.property⟩, Finset.mem_attach _ _, rfl⟩⟩) ∈ D T m
  let C : ∀ m, Finset (FullTuple (n m) s) := fun m ↦
    Finset.univ.filter fun u : FullTuple (n m) s ↦
      ∀ T : B.ssubsets, (fun j : mapT T ↦ u ⟨j.val, Finset.mem_univ _⟩) ∈ D' T m
  refine ⟨C, ?_, fun σ ↦ ?_⟩
  · have hEq_inter : (⋂ T : B.ssubsets, internalSet T.val (D T)) =
        ⋂ T ∈ (Finset.univ : Finset B.ssubsets), internalSet T.val (D T) := by ext x; simp
    rw [hEq_inter, hCB_eq]; congr 1; funext m; ext v; rw [hCB_mem m v]
    simp only [pullFinset, C, D', Finset.mem_filter, Finset.mem_univ, true_and, true_implies]
    refine forall_congr' fun T ↦ iff_of_eq (congrArg (· ∈ D T m) (funext fun i ↦ ?_))
    exact congrArg v
      ((Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hB)).symm_apply_apply _).symm
  · let permIdx : B.ssubsets → Finset (Fin s) := fun T ↦ (mapT T).image σ
    have hperm_ssub : ∀ T : B.ssubsets, permIdx T ⊂ FullIdx s := fun T ↦ by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun hEq ↦ ?_⟩
      have h1 : #(permIdx T) ≤ #(mapT T) := Finset.card_image_le
      have h2 : #(permIdx T) = s := by rw [hEq, card_fullIdx s]
      have h3 := hmapT_lt T; omega
    let Dσ : ∀ T : B.ssubsets, ∀ m, Finset (permIdx T → Fin (n m)) := fun T m ↦
      Finset.univ.filter fun w : permIdx T → Fin (n m) ↦
        (fun j : mapT T ↦ w ⟨σ j.val, Finset.mem_image_of_mem _ j.property⟩) ∈ D' T m
    obtain ⟨Cσ, hCσ_eq, hCσ_mem⟩ := biInter_internalSet_eq_sub Finset.univ (FullIdx s)
      (fun T : B.ssubsets ↦ permIdx T) (fun T _ ↦ Finset.subset_univ _) Dσ
    have hC_eq : (fun m ↦ Finset.univ.filter fun v ↦ permFullTuple σ v ∈ C m) = Cσ := by
      funext m; ext v; rw [hCσ_mem m v]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_implies, C, Dσ, permFullTuple]
    rw [hC_eq, ← hCσ_eq]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun T _ ↦
      loebSub_le_loebLower (hperm_ssub T) _ (measurableSet_loebSub_internalSet _ _)

/-- Factoring the real Loeb measure of the intersection of two distinct singleton internal sets. -/
lemma loebReal_inter_singleton {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ}
    (a b : Fin k) (hab : a ≠ b)
    (A : ∀ m, Finset (({a} : Finset (Fin k)) → Fin (n m)))
    (B : ∀ m, Finset (({b} : Finset (Fin k)) → Fin (n m))) :
    (loebMeasure n hn k).real
        (internalSet ({a} : Finset (Fin k)) A ∩ internalSet ({b} : Finset (Fin k)) B) =
      (loebMeasure n hn k).real (internalSet ({a} : Finset (Fin k)) A) *
        (loebMeasure n hn k).real (internalSet ({b} : Finset (Fin k)) B) := by
  let S : Finset (Fin k) := {a, b}
  have haS : ({a} : Finset (Fin k)) ⊆ S := Finset.singleton_subset_iff.mpr (by simp [S])
  have hbS : ({b} : Finset (Fin k)) ⊆ S := Finset.singleton_subset_iff.mpr (by simp [S])
  have hS_card : #S = 2 := Finset.card_pair hab
  let D : ∀ m, Finset (S → Fin (n m)) := fun m ↦
    liftFinset haS (A m) ∩ liftFinset hbS (B m)
  have hinter_eq : internalSet ({a} : Finset (Fin k)) A ∩ internalSet ({b} : Finset (Fin k)) B =
      internalSet S D := by
    rw [← internalSet_lift haS, ← internalSet_lift hbS, internalSet_inter]
  rw [hinter_eq, loebMeasure_real_internalSet, loebMeasure_real_internalSet,
    loebMeasure_real_internalSet]
  have hcardD : ∀ m, #(D m) = #(A m) * #(B m) := fun m ↦ by
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun u _ ↦ ((fun i : ({a} : Finset (Fin k)) ↦ u ⟨i.val, haS i.property⟩),
                  (fun j : ({b} : Finset (Fin k)) ↦ u ⟨j.val, hbS j.property⟩)))
      (fun u hu ↦ by
        simp only [D, Finset.mem_inter, mem_liftFinset, Finset.mem_product] at hu ⊢
        exact hu)
      (fun u₁ _ u₂ _ hEq ↦ by
        funext ⟨v, hv⟩
        rcases Finset.mem_insert.mp hv with rfl | hvb
        · exact congrFun (congrArg Prod.fst hEq) ⟨v, Finset.mem_singleton_self v⟩
        · have hv' : v = b := Finset.mem_singleton.mp hvb
          subst hv'; exact congrFun (congrArg Prod.snd hEq) ⟨v, Finset.mem_singleton_self v⟩)
      (fun p hp ↦ by
        simp only [Finset.mem_product] at hp
        refine ⟨fun v ↦ if hv : v.val = a then p.1 ⟨a, Finset.mem_singleton_self a⟩
          else p.2 ⟨b, Finset.mem_singleton_self b⟩, ?_, ?_⟩
        · simp only [D, Finset.mem_inter, mem_liftFinset]
          refine ⟨?_, ?_⟩
          · convert hp.1 using 1; funext ⟨x, hx⟩
            have hx' : x = a := Finset.mem_singleton.mp hx; subst hx'; simp
          · convert hp.2 using 1; funext ⟨x, hx⟩
            have hx' : x = b := Finset.mem_singleton.mp hx; subst hx'
            simp [hab.symm]
        · refine Prod.ext (funext fun ⟨x, hx⟩ ↦ ?_) (funext fun ⟨x, hx⟩ ↦ ?_)
          · have hx' : x = a := Finset.mem_singleton.mp hx; subst hx'; simp
          · have hx' : x = b := Finset.mem_singleton.mp hx; subst hx'; simp [hab.symm])
  have hseq_eq : (fun m ↦ (#(D m) : ℝ) / (n m : ℝ) ^ #S) =
      fun m ↦ ((#(A m) : ℝ) / (n m : ℝ) ^ #({a} : Finset (Fin k))) *
        ((#(B m) : ℝ) / (n m : ℝ) ^ #({b} : Finset (Fin k))) := by
    funext m; rw [hcardD m, hS_card, Finset.card_singleton, Finset.card_singleton,
      Nat.cast_mul, sq]; ring
  rw [hseq_eq]
  have hA_bdd : ∀ᶠ m in (freeUltrafilter : Filter ℕ),
      (#(A m) : ℝ) / (n m : ℝ) ^ #({a} : Finset (Fin k)) ∈ Set.Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun m ↦ density_mem_Icc (hn m) {a} (A m)
  have hB_bdd : ∀ᶠ m in (freeUltrafilter : Filter ℕ),
      (#(B m) : ℝ) / (n m : ℝ) ^ #({b} : Finset (Fin k)) ∈ Set.Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun m ↦ density_mem_Icc (hn m) {b} (B m)
  have hAB_bdd : ∀ᶠ m in (freeUltrafilter : Filter ℕ),
      ((#(A m) : ℝ) / (n m : ℝ) ^ #({a} : Finset (Fin k))) *
        ((#(B m) : ℝ) / (n m : ℝ) ^ #({b} : Finset (Fin k))) ∈ Set.Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun m ↦
      ⟨mul_nonneg (density_mem_Icc (hn m) {a} (A m)).1 (density_mem_Icc (hn m) {b} (B m)).1,
       by nlinarith [(density_mem_Icc (hn m) {a} (A m)).1, (density_mem_Icc (hn m) {a} (A m)).2,
         (density_mem_Icc (hn m) {b} (B m)).1, (density_mem_Icc (hn m) {b} (B m)).2]⟩
  exact tendsto_nhds_unique (tendsto_ultraLim_of_bdd hAB_bdd).1
    ((tendsto_ultraLim_of_bdd hA_bdd).1.mul (tendsto_ultraLim_of_bdd hB_bdd).1)

end PullbacksAndBitFamilies

end UniformHypergraphon
