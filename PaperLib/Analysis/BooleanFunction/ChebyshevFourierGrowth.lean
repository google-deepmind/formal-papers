module

public import PaperLib.Analysis.BooleanFunction.ChaosAsymptotics
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevOddBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Fourier Growth and Level Projections of Chebyshev Mean Polynomials

Connects powers of the Rademacher coordinate sum $S_n(x)^m$ on $\{0, 1\}^n$ with the
odd-multiplicity support `Finset.oddMultFinset` of tuples $\sigma : \mathrm{Fin}\,m \to
\mathrm{Fin}\,n$, derives exact vanishing, self-degree, and upper bounds for the tuple counts
$\#\{\sigma \mid \#(\mathrm{oddMultFinset}\,\sigma) = l\}$, and applies these to the Chebyshev mean
functions $H_{k, n}(x) := T_k(S_n(x) / n)$.

## Main declarations

- Rademacher power – `Finset.oddMultFinset` bridge:
  `BooleanFunction.rademacherSum_pow_eq_sum_walshChar`,
  `BooleanFunction.fourierCoeff_rademacherSum_pow`,
  `BooleanFunction.fourierLevelProj_rademacherSum_pow_false`.
- Odd-multiplicity support cardinality counts:
  `BooleanFunction.card_filter_card_oddMultFinset_eq_of_lt`,
  `BooleanFunction.card_filter_card_oddMultFinset_eq_of_odd`,
  `BooleanFunction.card_filter_card_oddMultFinset_self`,
  `BooleanFunction.card_filter_card_oddMultFinset_le`.
- Chebyshev mean polynomials and Fourier level growth:
  `BooleanFunction.chebyshevMeanSum`, `BooleanFunction.hasFourierDegreeLE_chebyshevMeanSum`,
  `BooleanFunction.norm_chebyshevMeanSum_le_one`, `BooleanFunction.chebyshevMeanSum_false`,
  `BooleanFunction.fourierCoeff_chebyshevMeanSum_eq_of_card_eq`,
  `BooleanFunction.chebyshevMeanCoeff`, `BooleanFunction.fourierCoeff_chebyshevMeanSum_eq`,
  `BooleanFunction.chebyshevMeanCoeff_eq_zero_of_odd`,
  `BooleanFunction.fourierLevelProj_chebyshevMeanSum_false`,
  `BooleanFunction.chebyshevGrowthConst`,
  `BooleanFunction.abs_fourierLevelProj_chebyshevMeanSum_sub_coeff_le`,
  `BooleanFunction.tendsto_fourierLevelProj_chebyshevMeanSum`,
  `BooleanFunction.chebyshevMeanCoeff_ne_zero_eventually`.
- Non-vacuity and sharpness witnesses:
  `BooleanFunction.chebyshevMeanSum_two_four_witness`,
  `BooleanFunction.chebyshevMeanSum_one_zero_false_ne_one`.

## References

* Alexandros Eskenazis, Haonan Zhang, *Approximation of polynomials from Walsh tail spaces*,
  arXiv:2311.09021 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open Filter Polynomial
open scoped BigOperators Finset Topology
open CommunicationComplexity (boolSign_false boolSign_true)

local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Rademacher Powers and Odd-Multiplicity Support -/

section RademacherPowers

private lemma walshChar_false {ι : Type*} (S : Finset ι) :
    walshChar S (fun _ : ι ↦ false) = 1 := by
  simp [walshChar_def, boolSign_false]

private lemma fourierLevelProj_const_of_ne {ι : Type*} [Fintype ι] {l : ℕ} (hl : l ≠ 0)
    (c : ℝ) :
    fourierLevelProj l (fun _ : Ω[ι] ↦ c) (fun _ ↦ false) = 0 := by
  rw [fourierLevelProj_def]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hSc : S.card = l := (Finset.mem_powersetCard.mp hS).2
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  simp [fourierCoeff_const, hne]

private lemma fourierLevelProj_sum_false {ι α : Type*} [Fintype ι] (l : ℕ) (s : Finset α)
    (f : α → Ω[ι] → ℝ) :
    fourierLevelProj l (fun x ↦ ∑ a ∈ s, f a x) (fun _ ↦ false) =
      ∑ a ∈ s, fourierLevelProj l (f a) (fun _ ↦ false) := by
  simp_rw [fourierLevelProj_def, walshChar_false, mul_one, fourierCoeff_sum]
  rw [Finset.sum_comm]

private lemma fourierLevelProj_smul_false {ι : Type*} [Fintype ι] (l : ℕ) (c : ℝ)
    (f : Ω[ι] → ℝ) :
    fourierLevelProj l (fun x ↦ c * f x) (fun _ ↦ false) =
      c * fourierLevelProj l f (fun _ ↦ false) := by
  simp_rw [fourierLevelProj_def, walshChar_false, mul_one, fourierCoeff_smul, Finset.mul_sum]

/-- Expansion of the $m$-th power of the Rademacher sum on $\{0, 1\}^n$ into Walsh characters
indexed by the odd-multiplicity support `Finset.oddMultFinset` of $m$-tuples in `Fin n`. -/
theorem rademacherSum_pow_eq_sum_walshChar (n m : ℕ) (x : Ω[Fin n]) :
    (rademacherSum n x) ^ m = ∑ σ : Fin m → Fin n, walshChar (Finset.oddMultFinset σ) x := by
  rw [rademacherSum_def, Finset.sum_pow', Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [walshChar_def]
  exact Finset.prod_comp_eq_prod_oddMultFinset σ (fun i ↦ CommunicationComplexity.boolSign (x i))
    (fun i ↦ CommunicationComplexity.boolSign_mul_self (x i))

/-- Exact Walsh–Fourier coefficient of `fun x ↦ rademacherSum n x ^ m` at `S : Finset (Fin n)`:
the count of $m$-tuples in `Fin n` whose odd-multiplicity support equals `S`. -/
theorem fourierCoeff_rademacherSum_pow (n m : ℕ) (S : Finset (Fin n)) :
    fourierCoeff (fun x ↦ rademacherSum n x ^ m) S =
      ((Finset.univ.filter (fun σ : Fin m → Fin n ↦ Finset.oddMultFinset σ = S)).card : ℝ) := by
  have hfun : (fun x : Ω[Fin n] ↦ rademacherSum n x ^ m) =
      fun x ↦ ∑ σ : Fin m → Fin n, walshChar (Finset.oddMultFinset σ) x :=
    funext fun x ↦ rademacherSum_pow_eq_sum_walshChar n m x
  rw [hfun, fourierCoeff_sum]
  simp_rw [fourierCoeff_walshChar, Finset.sum_boole]

/-- Level-$l$ Walsh–Fourier projection of `fun x ↦ rademacherSum n x ^ m` at the all-`false`
input: the count of $m$-tuples in `Fin n` whose odd-multiplicity support has size $l$. -/
theorem fourierLevelProj_rademacherSum_pow_false (l n m : ℕ) :
    fourierLevelProj l (fun x ↦ rademacherSum n x ^ m) (fun _ ↦ false) =
      ((Finset.univ.filter (fun σ : Fin m → Fin n ↦ #(Finset.oddMultFinset σ) = l)).card :
        ℝ) := by
  rw [fourierLevelProj_def]
  simp_rw [walshChar_false, mul_one, fourierCoeff_rademacherSum_pow]
  norm_cast
  symm
  rw [← Finset.univ_filter_card_eq]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun σ : Fin m → Fin n ↦ Finset.oddMultFinset σ)
    (s := Finset.univ.filter (fun σ : Fin m → Fin n ↦ #(Finset.oddMultFinset σ) = l))
    (t := Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = l))
    (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩)
  refine hpart.trans (Finset.sum_congr rfl fun S hS ↦ ?_)
  have hSc : S.card = l := (Finset.mem_filter.mp hS).2
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hSc, h⟩⟩

end RademacherPowers

/-! ### Combinatorial Bounds on Odd-Multiplicity Support Cardinalities -/

section OddMultCounts

/-- No $m$-tuple in `Fin n` can have an odd-multiplicity support of cardinality strictly
exceeding $m$. -/
theorem card_filter_card_oddMultFinset_eq_of_lt {m n l : ℕ} (hml : m < l) :
    #((Finset.univ : Finset (Fin m → Fin n)).filter
      (fun σ ↦ #(Finset.oddMultFinset σ) = l)) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ hcard
  have hle : #(Finset.oddMultFinset σ) ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_oddMultFinset_le σ
  omega

/-- Whenever `l ≤ m` and `m - l` is odd, no $m$-tuple in `Fin n` has odd-multiplicity support of
cardinality $l$. -/
theorem card_filter_card_oddMultFinset_eq_of_odd {m n l : ℕ} (hodd : Odd (m - l))
    (hle : l ≤ m) :
    #((Finset.univ : Finset (Fin m → Fin n)).filter
      (fun σ ↦ #(Finset.oddMultFinset σ) = l)) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ hcard
  have hmod : #(Finset.oddMultFinset σ) % 2 = m % 2 := by
    simpa [Fintype.card_fin] using Finset.card_oddMultFinset_mod_two σ
  have hodd_iff : (m - l) % 2 = 1 := Nat.odd_iff.mp hodd
  omega

private lemma card_oddMultFinset_eq_iff_injective {l n : ℕ} (σ : Fin l → Fin n) :
    #(Finset.oddMultFinset σ) = l ↔ Function.Injective σ := by
  constructor
  · intro hcard
    have hle_img : l ≤ #(Finset.univ.image σ) :=
      Nat.le_trans (le_of_eq hcard.symm) (Finset.card_le_card (Finset.oddMultFinset_subset_image σ))
    have himg_eq : #(Finset.univ.image σ) = #(Finset.univ : Finset (Fin l)) :=
      le_antisymm (Finset.card_image_le) (by simpa using hle_img)
    intro i j hij
    exact Finset.card_image_iff.mp himg_eq (Finset.mem_univ i) (Finset.mem_univ j) hij
  · intro hinj
    have hsub : Finset.univ.image σ ⊆ Finset.oddMultFinset σ := by
      intro b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      rw [Finset.mem_oddMultFinset]
      have hfilt : Finset.univ.filter (fun a : Fin l ↦ σ a = σ i) = {i} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ hinj h, fun h ↦ h ▸ rfl⟩
      rw [hfilt, Finset.card_singleton]
      exact odd_one
    have heq := Finset.Subset.antisymm (Finset.oddMultFinset_subset_image σ) hsub
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- The number of $l$-tuples in `Fin n` whose odd-multiplicity support has size $l$ equals the
falling factorial `n.descFactorial l`. -/
theorem card_filter_card_oddMultFinset_self (l n : ℕ) :
    #((Finset.univ : Finset (Fin l → Fin n)).filter
      (fun σ ↦ #(Finset.oddMultFinset σ) = l)) = n.descFactorial l := by
  let _ : Fintype (Fin l ↪ Fin n) := Fintype.ofFinite _
  have hfilt : (Finset.univ : Finset (Fin l → Fin n)).filter
      (fun σ ↦ #(Finset.oddMultFinset σ) = l) =
      (Finset.univ : Finset (Fin l → Fin n)).filter (fun σ ↦ Function.Injective σ) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact card_oddMultFinset_eq_iff_injective σ
  rw [hfilt]
  have hbij : #((Finset.univ : Finset (Fin l → Fin n)).filter (fun σ ↦ Function.Injective σ)) =
      #(Finset.univ : Finset (Fin l ↪ Fin n)) := by
    refine Finset.card_bij (fun σ hσ ↦ ⟨σ, (Finset.mem_filter.mp hσ).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congr_arg DFunLike.coe h)
      (fun f _ ↦ ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.injective⟩, rfl⟩)
  rw [hbij, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

private lemma card_image_min_oddMultFinset {m n : ℕ} (σ : Fin m → Fin n) :
    ∃ A : Finset (Fin m), A.card = #(Finset.oddMultFinset σ) ∧
      ∀ c : Fin n, Even #{a ∈ Aᶜ | σ a = c} := by
  have hne : ∀ b ∈ Finset.oddMultFinset σ,
      (Finset.univ.filter fun a : Fin m ↦ σ a = b).Nonempty := fun b hb ↦ by
    have hodd : Odd #{a : Fin m | σ a = b} := Finset.mem_oddMultFinset.mp hb
    exact Finset.card_pos.mp (by rcases hodd with ⟨t, ht⟩; omega)
  let pick : ∀ b : Fin n, b ∈ Finset.oddMultFinset σ → Fin m := fun b hb ↦
    (Finset.univ.filter fun a : Fin m ↦ σ a = b).min' (hne b hb)
  have hpick_spec : ∀ b (hb : b ∈ Finset.oddMultFinset σ), σ (pick b hb) = b := fun b hb ↦
    (Finset.mem_filter.mp (Finset.min'_mem _ (hne b hb))).2
  let A : Finset (Fin m) := (Finset.oddMultFinset σ).attach.image fun b ↦ pick b.val b.property
  refine ⟨A, ?_, fun c ↦ ?_⟩
  · rw [Finset.card_image_of_injective, Finset.card_attach]
    rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ heq
    have h12 : b₁ = b₂ := by
      have h := congr_arg σ heq
      rwa [hpick_spec b₁ hb₁, hpick_spec b₂ hb₂] at h
    exact Subtype.ext h12
  · by_cases hc : c ∈ Finset.oddMultFinset σ
    · have huniq : Finset.univ.filter (fun a : Fin m ↦ σ a = c) ∩ A = {pick c hc} := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, A, Finset.mem_image]
        constructor
        · rintro ⟨hσa, ⟨b, hb⟩, _, rfl⟩
          have hbc : b = c := (hpick_spec b hb).symm.trans hσa
          subst hbc
          rfl
        · rintro rfl
          exact ⟨hpick_spec c hc, ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩⟩
      have hsplit : #(Finset.univ.filter (fun a : Fin m ↦ σ a = c)) =
          #((Finset.univ.filter (fun a : Fin m ↦ σ a = c)) \ A) +
            #((Finset.univ.filter (fun a : Fin m ↦ σ a = c)) ∩ A) :=
        (Finset.card_sdiff_add_card_inter _ A).symm
      have heq_filt : Aᶜ.filter (fun a : Fin m ↦ σ a = c) =
          (Finset.univ.filter (fun a : Fin m ↦ σ a = c)) \ A := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        exact and_comm
      rw [huniq, Finset.card_singleton, ← heq_filt] at hsplit
      have hodd : Odd #(Finset.univ.filter (fun a : Fin m ↦ σ a = c)) :=
        Finset.mem_oddMultFinset.mp hc
      rcases hodd with ⟨t, ht⟩
      exact ⟨t, by omega⟩
    · have hdisj : Disjoint (Finset.univ.filter (fun a : Fin m ↦ σ a = c)) A := by
        rw [Finset.disjoint_left]
        intro a ha haA
        have hσa : σ a = c := (Finset.mem_filter.mp ha).2
        obtain ⟨⟨b, hb⟩, _, rfl⟩ := Finset.mem_image.mp haA
        exact hc ((hσa ▸ hpick_spec b hb) ▸ hb)
      have heq_filt : Aᶜ.filter (fun a : Fin m ↦ σ a = c) =
          Finset.univ.filter (fun a : Fin m ↦ σ a = c) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.disjoint_left.mp hdisj
          (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩), h⟩⟩
      rw [heq_filt, ← Nat.not_odd_iff_even]
      exact fun hodd ↦ hc (Finset.mem_oddMultFinset.mpr hodd)

/-- Upper bound for the number of $m$-tuples in `Fin n` with odd-multiplicity support of size
`l`: when `l ≤ m` and `m - l` is even with `r = (m - l) / 2`, the count is at most
`m.choose l * n ^ l * (2 * r) ^ r * n ^ r`. -/
theorem card_filter_card_oddMultFinset_le {m n l : ℕ} (hle : l ≤ m) (heven : Even (m - l)) :
    #((Finset.univ : Finset (Fin m → Fin n)).filter
      (fun σ ↦ #(Finset.oddMultFinset σ) = l)) ≤
      m.choose l * n ^ l * (2 * ((m - l) / 2)) ^ ((m - l) / 2) * n ^ ((m - l) / 2) := by
  set r : ℕ := (m - l) / 2
  have hmr : m - l = 2 * r := by
    rcases heven with ⟨t, ht⟩
    dsimp [r]
    omega
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hl0 : l = 0 := Nat.eq_zero_of_le_zero hle
      subst hl0
      calc #((Finset.univ : Finset (Fin 0 → Fin 0)).filter
              (fun σ ↦ #(Finset.oddMultFinset σ) = 0))
          ≤ #(Finset.univ : Finset (Fin 0 → Fin 0)) := Finset.card_filter_le _ _
        _ = 1 := by simp
        _ = (0 : ℕ).choose 0 * 0 ^ 0 * (2 * r) ^ r * 0 ^ r := by simp [r]
    · rw [Finset.filter_eq_empty_iff.mpr fun σ _ ↦ Fin.elim0 (σ ⟨0, hm_pos⟩)]
      simp
  let P : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard l
  let E : Finset (Fin (2 * r) → Fin n) :=
    Finset.univ.filter fun τ ↦ Finset.oddMultFinset τ = ∅
  let T : Finset (Fin m → Fin n) :=
    Finset.univ.filter fun σ ↦ #(Finset.oddMultFinset σ) = l
  let recon : Finset (Fin m) × (Fin l → Fin n) × (Fin (2 * r) → Fin n) → (Fin m → Fin n) :=
    fun p i ↦
      if hA : p.1.card = l then
        if hi : i ∈ p.1 then
          p.2.1 ((p.1.orderIsoOfFin hA).symm ⟨i, hi⟩)
        else
          have hAc : p.1ᶜ.card = 2 * r := by
            rw [Finset.card_compl, Fintype.card_fin, hA, hmr]
          p.2.2 ((p.1ᶜ.orderIsoOfFin hAc).symm ⟨i, Finset.mem_compl.mpr hi⟩)
      else ⟨0, hn_pos⟩
  have hsub : T ⊆ (P ×ˢ ((Finset.univ : Finset (Fin l → Fin n)) ×ˢ E)).image recon := by
    intro σ hσ
    have hcard : #(Finset.oddMultFinset σ) = l := (Finset.mem_filter.mp hσ).2
    obtain ⟨A, hA_card, hA_even⟩ := card_image_min_oddMultFinset σ
    have hA : A.card = l := hA_card.trans hcard
    have hAc : Aᶜ.card = 2 * r := by rw [Finset.card_compl, Fintype.card_fin, hA, hmr]
    let α : Fin l → Fin n := fun j ↦ σ (A.orderIsoOfFin hA j)
    let τ : Fin (2 * r) → Fin n := fun j ↦ σ (Aᶜ.orderIsoOfFin hAc j)
    have hτ_mem : τ ∈ E := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ τ, ?_⟩
      ext c
      simp only [Finset.notMem_empty, iff_false, Finset.mem_oddMultFinset]
      have hcnt : #{j : Fin (2 * r) | τ j = c} = #{a ∈ Aᶜ | σ a = c} := by
        refine Finset.card_bij (fun j _ ↦ (Aᶜ.orderIsoOfFin hAc j).val)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨(Aᶜ.orderIsoOfFin hAc j).property,
            (Finset.mem_filter.mp hj).2⟩)
          (fun j₁ _ j₂ _ heq ↦ (Aᶜ.orderIsoOfFin hAc).injective (Subtype.ext heq))
          (fun a ha ↦ ⟨(Aᶜ.orderIsoOfFin hAc).symm ⟨a, (Finset.mem_filter.mp ha).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change σ ↑((Aᶜ.orderIsoOfFin hAc) ((Aᶜ.orderIsoOfFin hAc).symm _)) = c
              rw [OrderIso.apply_symm_apply]
              exact (Finset.mem_filter.mp ha).2⟩,
            by simp⟩)
      rw [hcnt, Nat.not_odd_iff_even]
      exact hA_even c
    have hrecon : recon (A, α, τ) = σ := by
      funext i
      dsimp [recon]
      split_ifs with hi
      · change σ ↑((A.orderIsoOfFin hA) ((A.orderIsoOfFin hA).symm ⟨i, hi⟩)) = σ i
        rw [OrderIso.apply_symm_apply]
      · change σ ↑((Aᶜ.orderIsoOfFin hAc) ((Aᶜ.orderIsoOfFin _).symm ⟨i, _⟩)) = σ i
        rw [OrderIso.apply_symm_apply]
    exact Finset.mem_image.mpr ⟨(A, α, τ), Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA⟩,
        Finset.mem_product.mpr ⟨Finset.mem_univ α, hτ_mem⟩⟩, hrecon⟩
  have hcard_T : #T ≤ m.choose l * n ^ l * #E := by
    calc #T
        ≤ #((P ×ˢ ((Finset.univ : Finset (Fin l → Fin n)) ×ˢ E)).image recon) :=
          Finset.card_le_card hsub
      _ ≤ #(P ×ˢ ((Finset.univ : Finset (Fin l → Fin n)) ×ˢ E)) := Finset.card_image_le
      _ = #P * (n ^ l * #E) := by simp [P, Finset.card_product]
      _ = m.choose l * n ^ l * #E := by simp [P, mul_assoc]
  calc #T
      ≤ m.choose l * n ^ l * #E := hcard_T
    _ ≤ m.choose l * n ^ l * ((2 * r) ^ r * n ^ r) :=
        Nat.mul_le_mul_left _ (Finset.card_filter_oddMultFinset_empty_fin_le r n)
    _ = m.choose l * n ^ l * (2 * r) ^ r * n ^ r := by ring

end OddMultCounts

/-! ### Chebyshev Mean Sums and Fourier Level Growth -/

section ChebyshevMean

/-- The degree-$k$ Chebyshev mean function on $\{0, 1\}^n$ (intended for `1 ≤ n`):
$H_{k, n}(x) := T_k\bigl(S_n(x) / n\bigr)$. -/
def chebyshevMeanSum (k n : ℕ) (x : Ω[Fin n]) : ℝ :=
  (Polynomial.Chebyshev.T ℝ k).eval (rademacherSum n x / (n : ℝ))

/-- Definitional unfolding of `BooleanFunction.chebyshevMeanSum`. -/
lemma chebyshevMeanSum_def (k n : ℕ) (x : Ω[Fin n]) :
    chebyshevMeanSum k n x = (Polynomial.Chebyshev.T ℝ k).eval (rademacherSum n x / (n : ℝ)) :=
  rfl

@[simp, grind =]
lemma chebyshevMeanSum_zero (n : ℕ) (x : Ω[Fin n]) : chebyshevMeanSum 0 n x = 1 := by
  simp [chebyshevMeanSum_def]

@[simp, grind =]
lemma chebyshevMeanSum_one (n : ℕ) (x : Ω[Fin n]) :
    chebyshevMeanSum 1 n x = rademacherSum n x / (n : ℝ) := by
  simp [chebyshevMeanSum_def]

private lemma chebyshevMeanSum_eq_sum (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (x : Ω[Fin n]) :
    chebyshevMeanSum k n x =
      ∑ m ∈ Finset.range (k + 1),
        ((Polynomial.Chebyshev.T ℝ k).coeff m / (n : ℝ) ^ m) * rademacherSum n x ^ m := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdeg : (Polynomial.Chebyshev.T ℝ (k : ℤ)).natDegree < k + 1 := by
    rw [Polynomial.Chebyshev.natDegree_T]
    simp
  rw [chebyshevMeanSum_def, Polynomial.eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [div_pow]
  field_simp [hn_ne]

private lemma hasFourierDegreeLE_rademacherSum_pow (n m : ℕ) :
    HasFourierDegreeLE m (fun x : Ω[Fin n] ↦ rademacherSum n x ^ m) := by
  rw [hasFourierDegreeLE_iff]
  intro S hS
  rw [fourierCoeff_rademacherSum_pow, Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro σ _ hσ
  have hle : #(Finset.oddMultFinset σ) ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_oddMultFinset_le σ
  rw [hσ] at hle
  omega

/-- For `1 ≤ n`, `chebyshevMeanSum k n` has Walsh–Fourier degree at most $k$. -/
theorem hasFourierDegreeLE_chebyshevMeanSum (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    HasFourierDegreeLE k (chebyshevMeanSum k n) := by
  rw [hasFourierDegreeLE_iff]
  intro S hS
  rw [show chebyshevMeanSum k n = fun x ↦ ∑ m ∈ Finset.range (k + 1),
      ((Polynomial.Chebyshev.T ℝ k).coeff m / (n : ℝ) ^ m) * rademacherSum n x ^ m from
    funext fun x ↦ chebyshevMeanSum_eq_sum k hn x, fourierCoeff_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [fourierCoeff_smul, hasFourierDegreeLE_rademacherSum_pow n m S (hmk.trans_lt hS), mul_zero]

/-- Uniform $\ell_\infty$ bound: for `1 ≤ n`, `‖chebyshevMeanSum k n‖ ≤ 1`. -/
theorem norm_chebyshevMeanSum_le_one (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ‖chebyshevMeanSum k n‖ ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ ?_
  rw [Real.norm_eq_abs, chebyshevMeanSum_def]
  refine Polynomial.Chebyshev.abs_eval_T_real_le_one k ?_
  rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos, rademacherSum_def]
  calc |∑ i : Fin n, CommunicationComplexity.boolSign (x i)|
      ≤ ∑ i : Fin n, |CommunicationComplexity.boolSign (x i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = (n : ℝ) := by simp

/-- At the all-`false` point, `chebyshevMeanSum k n (fun _ ↦ false) = 1` for `1 ≤ n`. -/
theorem chebyshevMeanSum_false (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    chebyshevMeanSum k n (fun _ ↦ false) = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr : rademacherSum n (fun _ ↦ false) = (n : ℝ) := by
    simp [rademacherSum_def, boolSign_false]
  rw [chebyshevMeanSum_def, hr, div_self hn_ne, Polynomial.Chebyshev.T_eval_one]

private lemma fourierCoeff_comp_perm {n : ℕ} (e : Fin n ≃ Fin n) (f : Ω[Fin n] → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (fun x ↦ f (x ∘ e)) S = fourierCoeff f (S.map e.symm.toEmbedding) := by
  let eΩ : Ω[Fin n] ≃ Ω[Fin n] :=
    { toFun := fun x ↦ x ∘ e
      invFun := fun y ↦ y ∘ e.symm
      left_inv := fun x ↦ funext fun i ↦ by simp
      right_inv := fun y ↦ funext fun i ↦ by simp }
  have hwalsh : ∀ x : Ω[Fin n],
      walshChar S x = walshChar (S.map e.symm.toEmbedding) (eΩ x) := fun x ↦ by
    rw [walshChar_def, walshChar_def, Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [eΩ]
  rw [fourierCoeff_def, cubeInner_def, fourierCoeff_def, cubeInner_def]
  simp_rw [hwalsh]
  exact cubeExpect_comp_equiv eΩ
    (fun y ↦ f y * walshChar (S.map e.symm.toEmbedding) y)

private lemma exists_perm_map_eq_of_card_eq {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hcard : S₁.card = S₂.card) :
    ∃ e : Fin n ≃ Fin n, S₁.map e.symm.toEmbedding = S₂ := by
  have h1 : Nonempty (S₁ ≃ S₂) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    simpa [Fintype.card_coe] using hcard
  have h2 : Nonempty ({a : Fin n // a ∉ S₁} ≃ {a : Fin n // a ∉ S₂}) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    simp [Fintype.card_subtype_compl, hcard]
  obtain ⟨e₁⟩ := h1
  obtain ⟨e₂⟩ := h2
  let e₀ : Fin n ≃ Fin n :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S₂)))
  refine ⟨e₀.symm, ?_⟩
  ext j
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.symm_symm]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hs : (Equiv.sumCompl (· ∈ S₁)).symm i = Sum.inl ⟨i, hi⟩ := by
      apply (Equiv.sumCompl (· ∈ S₁)).injective
      simp
    simp only [e₀, Equiv.trans_apply, hs, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.sumCompl_apply_inl]
    exact (e₁ ⟨i, hi⟩).property
  · intro hj
    let i : Fin n := (e₁.symm ⟨j, hj⟩).val
    have hi : i ∈ S₁ := (e₁.symm ⟨j, hj⟩).property
    refine ⟨i, hi, ?_⟩
    have hs : (Equiv.sumCompl (· ∈ S₁)).symm i = Sum.inl ⟨i, hi⟩ := by
      apply (Equiv.sumCompl (· ∈ S₁)).injective
      simp
    simp only [e₀, Equiv.trans_apply, hs, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.sumCompl_apply_inl]
    change (e₁ (e₁.symm ⟨j, hj⟩) : Fin n) = j
    simp

/-- Permutation symmetry: for `1 ≤ n`, the Walsh–Fourier coefficient of `chebyshevMeanSum k n` at
`S` depends only on `S.card`. -/
theorem fourierCoeff_chebyshevMeanSum_eq_of_card_eq (k : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {S₁ S₂ : Finset (Fin n)} (hcard : S₁.card = S₂.card) :
    fourierCoeff (chebyshevMeanSum k n) S₁ = fourierCoeff (chebyshevMeanSum k n) S₂ := by
  obtain ⟨e, he⟩ := exists_perm_map_eq_of_card_eq hcard
  have hinv : (fun x : Ω[Fin n] ↦ chebyshevMeanSum k n (x ∘ e)) = chebyshevMeanSum k n := by
    ext x
    rw [chebyshevMeanSum_eq_sum k hn, chebyshevMeanSum_eq_sum k hn]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hr : rademacherSum n (x ∘ e) = rademacherSum n x := by
      simp only [rademacherSum_def, Function.comp_apply]
      exact Fintype.sum_equiv e _ (fun i ↦ CommunicationComplexity.boolSign (x i)) (fun _ ↦ rfl)
    rw [hr]
  rw [← he, ← fourierCoeff_comp_perm e (chebyshevMeanSum k n) S₁, hinv]

private lemma card_canonSubset {n l : ℕ} (hln : l ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter fun i ↦ i.val < l).card = l := by
  have hbij : #((Finset.univ : Finset (Fin n)).filter fun i ↦ i.val < l) =
      #(Finset.univ : Finset (Fin l)) := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congr_arg (Fin.val : Fin l → ℕ) h))
      (fun j _ ↦ ⟨Fin.castLE hln j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
        Fin.ext rfl⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Common Walsh–Fourier coefficient of `chebyshevMeanSum k n` on subsets of cardinality $l$
(extended by `0` when `n < l`). -/
def chebyshevMeanCoeff (l k n : ℕ) : ℝ :=
  if l ≤ n then
    fourierCoeff (chebyshevMeanSum k n) ((Finset.univ : Finset (Fin n)).filter fun i ↦ i.val < l)
  else 0

/-- Definitional unfolding of `BooleanFunction.chebyshevMeanCoeff`. -/
lemma chebyshevMeanCoeff_def (l k n : ℕ) :
    chebyshevMeanCoeff l k n =
      if l ≤ n then
        fourierCoeff (chebyshevMeanSum k n)
          ((Finset.univ : Finset (Fin n)).filter fun i ↦ i.val < l)
      else 0 :=
  rfl

@[simp, grind =]
lemma chebyshevMeanCoeff_of_lt {l k n : ℕ} (hnl : n < l) : chebyshevMeanCoeff l k n = 0 := by
  simp [chebyshevMeanCoeff_def, not_le.mpr hnl]

@[simp, grind =]
lemma chebyshevMeanCoeff_zero_zero (n : ℕ) : chebyshevMeanCoeff 0 0 n = 1 := by
  have hfun : chebyshevMeanSum 0 n = fun _ ↦ 1 := funext (chebyshevMeanSum_zero n)
  simp [chebyshevMeanCoeff_def, hfun]

/-- Every Walsh–Fourier coefficient of `chebyshevMeanSum k n` at `S` equals
`chebyshevMeanCoeff S.card k n` (for `1 ≤ n`). -/
theorem fourierCoeff_chebyshevMeanSum_eq (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) :
    fourierCoeff (chebyshevMeanSum k n) S = chebyshevMeanCoeff S.card k n := by
  have hle : S.card ≤ n := S.card_le_univ.trans_eq (Fintype.card_fin n)
  simp only [chebyshevMeanCoeff_def, hle, ↓reduceIte]
  exact fourierCoeff_chebyshevMeanSum_eq_of_card_eq k hn (card_canonSubset hle).symm

/-- Parity vanishing: whenever `k - l` is odd, `chebyshevMeanCoeff l k n = 0`. -/
theorem chebyshevMeanCoeff_eq_zero_of_odd {l k : ℕ} (n : ℕ) (hodd : Odd (k - l)) :
    chebyshevMeanCoeff l k n = 0 := by
  by_cases hln : l ≤ n
  · have hlk : l ≤ k := by
      by_contra h
      have hkl : k - l = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
      rw [hkl] at hodd
      exact Nat.not_odd_zero hodd
    have hanti : (fun x : Ω[Fin n] ↦ chebyshevMeanSum k n (antipodal x)) =
        fun x ↦ (-1 : ℝ) ^ k * chebyshevMeanSum k n x := by
      ext x
      have hr : rademacherSum n (antipodal x) = -rademacherSum n x := by
        simp [rademacherSum_def, antipodal_apply, CommunicationComplexity.boolSign_not,
          Finset.sum_neg_distrib]
      rw [chebyshevMeanSum_def, chebyshevMeanSum_def, hr, neg_div]
      simp
    let S₀ : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter fun i ↦ i.val < l
    have hfc := fourierCoeff_antipodal (chebyshevMeanSum k n) S₀
    rw [hanti, fourierCoeff_smul, card_canonSubset hln] at hfc
    have hsign : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ l) := by
      obtain ⟨r, hr⟩ := hodd
      rw [show k = l + (2 * r + 1) by omega, pow_add, pow_add, pow_mul]
      norm_num
    simp only [chebyshevMeanCoeff_def, hln, ↓reduceIte]
    have hzero : (-1 : ℝ) ^ l * fourierCoeff (chebyshevMeanSum k n) S₀ = 0 := by
      rw [hsign] at hfc
      linarith
    rcases neg_one_pow_eq_or ℝ l with hl | hl <;> rw [hl] at hzero <;> linarith
  · simp [chebyshevMeanCoeff_def, hln]

/-- Level-$l$ Walsh–Fourier projection of `chebyshevMeanSum k n` at the all-`false` input equals
`(n.choose l : ℝ) * chebyshevMeanCoeff l k n` (for `1 ≤ n`). -/
theorem fourierLevelProj_chebyshevMeanSum_false (l k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    fourierLevelProj l (chebyshevMeanSum k n) (fun _ ↦ false) =
      (n.choose l : ℝ) * chebyshevMeanCoeff l k n := by
  rw [fourierLevelProj_def]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard l,
      fourierCoeff (chebyshevMeanSum k n) S * walshChar S (fun _ ↦ false) =
        chebyshevMeanCoeff l k n := fun S hS ↦ by
    have hSc : S.card = l := (Finset.mem_powersetCard.mp hS).2
    rw [walshChar_false, mul_one, fourierCoeff_chebyshevMeanSum_eq k hn S, hSc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Explicit constant bounding the $O(1 / n)$ discrepancy between the level-$l$ Fourier projection
of `chebyshevMeanSum k n` at all-`false` and the $l$-th coefficient of $T_k$. -/
def chebyshevGrowthConst (k : ℕ) : ℝ :=
  Real.exp (k : ℝ) * ((k : ℝ) ^ 2 + (2 * (k : ℝ)) ^ k)

/-- Definitional unfolding of `BooleanFunction.chebyshevGrowthConst`. -/
lemma chebyshevGrowthConst_def (k : ℕ) :
    chebyshevGrowthConst k = Real.exp (k : ℝ) * ((k : ℝ) ^ 2 + (2 * (k : ℝ)) ^ k) :=
  rfl

/-- Nonnegativity of `BooleanFunction.chebyshevGrowthConst`. -/
lemma chebyshevGrowthConst_nonneg (k : ℕ) : 0 ≤ chebyshevGrowthConst k := by
  rw [chebyshevGrowthConst_def]
  positivity

private lemma one_sub_prod_one_sub_le_sum {n : ℕ} (hn : 1 ≤ n) (l : ℕ) (hln : l ≤ n) :
    0 ≤ ∏ j ∈ Finset.range l, (1 - (j : ℝ) / (n : ℝ)) ∧
      ∏ j ∈ Finset.range l, (1 - (j : ℝ) / (n : ℝ)) ≤ 1 ∧
      1 - ∏ j ∈ Finset.range l, (1 - (j : ℝ) / (n : ℝ)) ≤
        ∑ j ∈ Finset.range l, (j : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  induction l with
  | zero => simp
  | succ l ih =>
    obtain ⟨h0, h1, hsum⟩ := ih (Nat.le_of_succ_le hln)
    have hjn : (l : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr (Nat.le_of_succ_le hln))
    have hj0 : 0 ≤ (l : ℝ) / (n : ℝ) := by positivity
    have hfac0 : 0 ≤ 1 - (l : ℝ) / (n : ℝ) := sub_nonneg.mpr hjn
    have hfac1 : 1 - (l : ℝ) / (n : ℝ) ≤ 1 := sub_le_self 1 hj0
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    refine ⟨mul_nonneg h0 hfac0, by nlinarith, by nlinarith⟩

private lemma abs_descFactorial_div_pow_sub_one_le {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    |(n.descFactorial l : ℝ) / (n : ℝ) ^ l - 1| ≤ (l : ℝ) ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle1 : (n.descFactorial l : ℝ) / (n : ℝ) ^ l ≤ 1 := by
    rw [div_le_one (pow_pos hn_pos l)]
    exact_mod_cast Nat.descFactorial_le_pow n l
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle1)]
  by_cases hln : l ≤ n
  · have hprod : (n.descFactorial l : ℝ) / (n : ℝ) ^ l =
        ∏ j ∈ Finset.range l, (1 - (j : ℝ) / (n : ℝ)) := by
      have hdesc : (n.descFactorial l : ℝ) = ∏ j ∈ Finset.range l, ((n : ℝ) - (j : ℝ)) := by
        have hnat := congr_arg (Nat.cast (R := ℝ)) (Nat.descFactorial_eq_prod_range n l)
        push_cast at hnat
        rw [hnat]
        exact Finset.prod_congr rfl fun j hj ↦
          Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hln)
      rw [hdesc, show (n : ℝ) ^ l = ∏ _j ∈ Finset.range l, (n : ℝ) by simp,
        ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by field_simp [hn_pos.ne']
    rw [hprod]
    refine (one_sub_prod_one_sub_le_sum hn l hln).2.2.trans ?_
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    calc ∑ j ∈ Finset.range l, (j : ℝ)
        ≤ ∑ _j ∈ Finset.range l, (l : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ by exact_mod_cast (Finset.mem_range.mp hj).le
      _ = (l : ℝ) ^ 2 := by simp [sq]
  · have hnl : n < l := Nat.lt_of_not_ge hln
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hnl, Nat.cast_zero, zero_div, sub_zero,
      one_le_div hn_pos]
    have hn_le_l : (n : ℝ) ≤ (l : ℝ) := by exact_mod_cast hnl.le
    have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by
      have : 1 ≤ l := by omega
      exact_mod_cast this
    nlinarith

private lemma oddMultCount_div_pow_le {k m n l : ℕ} (hn : 1 ≤ n) (hmk : m ≤ k) (hmne : m ≠ l) :
    ((Finset.univ.filter (fun σ : Fin m → Fin n ↦ #(Finset.oddMultFinset σ) = l)).card : ℝ) /
        (n : ℝ) ^ m ≤
      (2 * (k : ℝ)) ^ k / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hml : m < l
  · rw [card_filter_card_oddMultFinset_eq_of_lt hml, Nat.cast_zero, zero_div]
    positivity
  · have hlm : l < m := lt_of_le_of_ne (le_of_not_gt hml) hmne.symm
    rcases Nat.even_or_odd (m - l) with heven | hodd
    · set r : ℕ := (m - l) / 2
      have hr1 : 1 ≤ r := by
        rcases heven with ⟨t, ht⟩
        dsimp [r]
        omega
      have hmr : m = l + 2 * r := by
        rcases heven with ⟨t, ht⟩
        dsimp [r]
        omega
      have hcnt_le :
          ((Finset.univ.filter (fun σ : Fin m → Fin n ↦
              #(Finset.oddMultFinset σ) = l)).card : ℝ) ≤
            (m.choose l : ℝ) * (n : ℝ) ^ l * (2 * (r : ℝ)) ^ r * (n : ℝ) ^ r := by
        exact_mod_cast card_filter_card_oddMultFinset_le hlm.le heven
      have hpow_m : (n : ℝ) ^ m = (n : ℝ) ^ l * (n : ℝ) ^ r * (n : ℝ) ^ r := by
        rw [hmr, two_mul, ← add_assoc, pow_add, pow_add]
      have hdiv_le :
          ((Finset.univ.filter (fun σ : Fin m → Fin n ↦
              #(Finset.oddMultFinset σ) = l)).card : ℝ) / (n : ℝ) ^ m ≤
            (m.choose l : ℝ) * (2 * (r : ℝ)) ^ r / (n : ℝ) ^ r := by
        rw [div_le_div_iff₀ (pow_pos hn_pos m) (pow_pos hn_pos r), hpow_m]
        calc _ ≤ ((m.choose l : ℝ) * (n : ℝ) ^ l * (2 * (r : ℝ)) ^ r * (n : ℝ) ^ r) *
              (n : ℝ) ^ r :=
              mul_le_mul_of_nonneg_right hcnt_le (pow_nonneg hn_pos.le r)
          _ = (m.choose l : ℝ) * (2 * (r : ℝ)) ^ r *
              ((n : ℝ) ^ l * (n : ℝ) ^ r * (n : ℝ) ^ r) := by ring
      have hn_le_pow : (n : ℝ) ≤ (n : ℝ) ^ r := le_self_pow₀ (by exact_mod_cast hn) (by omega)
      have hk1 : 1 ≤ k := by omega
      have hrk : r ≤ k := by omega
      have h2rk : 2 * r ≤ k := by omega
      have hch_le : (m.choose l : ℝ) ≤ (2 : ℝ) ^ k := by
        calc (m.choose l : ℝ)
            ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.choose_le_two_pow m l
          _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hmk
      have hpow_rk : (2 * (r : ℝ)) ^ r ≤ (k : ℝ) ^ k := by
        calc (2 * (r : ℝ)) ^ r
            ≤ (k : ℝ) ^ r := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2rk) r
          _ ≤ (k : ℝ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hk1) hrk
      have hnum_le : (m.choose l : ℝ) * (2 * (r : ℝ)) ^ r ≤ (2 * (k : ℝ)) ^ k := by
        calc (m.choose l : ℝ) * (2 * (r : ℝ)) ^ r
            ≤ (2 : ℝ) ^ k * (k : ℝ) ^ k :=
              mul_le_mul hch_le hpow_rk (by positivity) (by positivity)
          _ = (2 * (k : ℝ)) ^ k := by rw [mul_pow]
      exact hdiv_le.trans (div_le_div₀ (by positivity) hnum_le hn_pos hn_le_pow)
    · rw [card_filter_card_oddMultFinset_eq_of_odd hodd hlm.le, Nat.cast_zero, zero_div]
      positivity

/-- Quantitative $O(1 / n)$ error bound between the level-$l$ Fourier projection of
`chebyshevMeanSum k n` at all-`false` and the $l$-th monomial coefficient of $T_k$. -/
theorem abs_fourierLevelProj_chebyshevMeanSum_sub_coeff_le {k n l : ℕ} (hn : 1 ≤ n)
    (hlk : l ≤ k) :
    |fourierLevelProj l (chebyshevMeanSum k n) (fun _ ↦ false) -
        (Polynomial.Chebyshev.T ℝ k).coeff l| ≤
      chebyshevGrowthConst k / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let c : ℕ → ℝ := fun m ↦ (Polynomial.Chebyshev.T ℝ k).coeff m
  let N : ℕ → ℝ := fun m ↦
    ((Finset.univ.filter (fun σ : Fin m → Fin n ↦ #(Finset.oddMultFinset σ) = l)).card : ℝ)
  have hexp :
      fourierLevelProj l (chebyshevMeanSum k n) (fun _ ↦ false) =
        ∑ m ∈ Finset.range (k + 1), (c m / (n : ℝ) ^ m) * N m := by
    rw [show chebyshevMeanSum k n = fun x ↦ ∑ m ∈ Finset.range (k + 1),
        (c m / (n : ℝ) ^ m) * rademacherSum n x ^ m from
      funext fun x ↦ chebyshevMeanSum_eq_sum k hn x, fourierLevelProj_sum_false]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [fourierLevelProj_smul_false, fourierLevelProj_rademacherSum_pow_false]
  have hl_mem : l ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hlk)
  have hsplit :
      fourierLevelProj l (chebyshevMeanSum k n) (fun _ ↦ false) - c l =
        c l * ((n.descFactorial l : ℝ) / (n : ℝ) ^ l - 1) +
          ∑ m ∈ (Finset.range (k + 1)).erase l, c m * (N m / (n : ℝ) ^ m) := by
    rw [hexp, ← Finset.add_sum_erase _ _ hl_mem]
    have hNl : N l = (n.descFactorial l : ℝ) := by
      dsimp [N]
      exact_mod_cast card_filter_card_oddMultFinset_self l n
    rw [hNl]
    have hcongr :
        ∑ m ∈ (Finset.range (k + 1)).erase l, (c m / (n : ℝ) ^ m) * N m =
          ∑ m ∈ (Finset.range (k + 1)).erase l, c m * (N m / (n : ℝ) ^ m) :=
      Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hcongr]
    ring
  have hterm1 : |c l * ((n.descFactorial l : ℝ) / (n : ℝ) ^ l - 1)| ≤
      Real.exp (k : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) := by
    rw [abs_mul]
    have hcl : |c l| ≤ Real.exp (k : ℝ) :=
      (Finset.single_le_sum (fun m _ ↦ abs_nonneg (c m)) hl_mem).trans
        (Polynomial.Chebyshev.sum_abs_coeff_T_le_exp k)
    have hdesc : |(n.descFactorial l : ℝ) / (n : ℝ) ^ l - 1| ≤ (k : ℝ) ^ 2 / (n : ℝ) :=
      (abs_descFactorial_div_pow_sub_one_le hn l).trans
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg l) (by exact_mod_cast hlk) 2) hn_pos.le)
    exact (mul_le_mul hcl hdesc (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
  have hterm2 :
      |∑ m ∈ (Finset.range (k + 1)).erase l, c m * (N m / (n : ℝ) ^ m)| ≤
        Real.exp (k : ℝ) * (2 * (k : ℝ)) ^ k / (n : ℝ) := by
    calc |∑ m ∈ (Finset.range (k + 1)).erase l, c m * (N m / (n : ℝ) ^ m)|
        ≤ ∑ m ∈ (Finset.range (k + 1)).erase l, |c m * (N m / (n : ℝ) ^ m)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ (Finset.range (k + 1)).erase l, |c m| * ((2 * (k : ℝ)) ^ k / (n : ℝ)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [abs_mul]
          have hN_nn : 0 ≤ N m / (n : ℝ) ^ m := by
            dsimp [N]
            positivity
          rw [abs_of_nonneg hN_nn]
          exact mul_le_mul_of_nonneg_left
            (oddMultCount_div_pow_le hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp
              (Finset.mem_of_mem_erase hm))) (Finset.ne_of_mem_erase hm)) (abs_nonneg _)
      _ ≤ ∑ m ∈ Finset.range (k + 1), |c m| * ((2 * (k : ℝ)) ^ k / (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by positivity
      _ = (∑ m ∈ Finset.range (k + 1), |c m|) * ((2 * (k : ℝ)) ^ k / (n : ℝ)) := by
          rw [← Finset.sum_mul]
      _ ≤ Real.exp (k : ℝ) * ((2 * (k : ℝ)) ^ k / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (Polynomial.Chebyshev.sum_abs_coeff_T_le_exp k)
            (by positivity)
      _ = Real.exp (k : ℝ) * (2 * (k : ℝ)) ^ k / (n : ℝ) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq ?_)
  rw [chebyshevGrowthConst_def]
  ring

/-- Asymptotic convergence: for all $l, k \in \mathbb{N}$,
`fourierLevelProj l (chebyshevMeanSum k n) (fun _ ↦ false) → (T ℝ k).coeff l` as $n \to \infty$. -/
theorem tendsto_fourierLevelProj_chebyshevMeanSum (l k : ℕ) :
    Tendsto (fun n ↦ fourierLevelProj l (chebyshevMeanSum k n) (fun _ ↦ false)) atTop
      (𝓝 ((Polynomial.Chebyshev.T ℝ k).coeff l)) := by
  by_cases hlk : l ≤ k
  · have hbound : Tendsto (fun n : ℕ ↦ chebyshevGrowthConst k / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa [Real.norm_eq_abs] using abs_fourierLevelProj_chebyshevMeanSum_sub_coeff_le hn hlk
  · have hkl : k < l := lt_of_not_ge hlk
    have hcoeff0 : (Polynomial.Chebyshev.T ℝ k).coeff l = 0 := by
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      rw [Polynomial.Chebyshev.natDegree_T]
      simpa using hkl
    rw [hcoeff0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    symm
    rw [fourierLevelProj_def]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hSc : k < S.card := (Finset.mem_powersetCard.mp hS).2 ▸ hkl
    rw [hasFourierDegreeLE_chebyshevMeanSum k hn S hSc, zero_mul]

private lemma coeff_T_ne_zero_of_even {l k : ℕ} (hlk : l ≤ k) (heven : Even (k - l)) :
    (Polynomial.Chebyshev.T ℝ k).coeff l ≠ 0 := by
  cases k with
  | zero =>
    have hl0 : l = 0 := Nat.eq_zero_of_le_zero hlk
    subst hl0
    simp
  | succ k =>
    obtain ⟨i, hi⟩ := heven
    have h2i : k + 1 - l = 2 * i := by omega
    have hik : i ≤ (k + 1) / 2 := by omega
    have hT := Polynomial.Chebyshev.T_eq_sum_chebyshevPowerCoeff (d := k + 1) (Nat.succ_pos k)
    rw [hT, ← Polynomial.lcoeff_apply, map_sum,
      Finset.sum_eq_single i
        (fun j hj hjne ↦ by
          have hjk : j ≤ (k + 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          simp [show l ≠ k + 1 - 2 * j by omega])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hik)) hnot),
      Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      show k + 1 - 2 * i = l by omega]
    simp only [↓reduceIte, mul_one, Polynomial.Chebyshev.chebyshevPowerCoeff_def]
    have h1 : ((k + 1 : ℕ) : ℝ) / 2 ≠ 0 := by positivity
    have h2 : (-1 : ℝ) ^ i ≠ 0 := pow_ne_zero i (by norm_num)
    have h3 : (((k + 1 - i - 1).factorial : ℝ) /
        ((i.factorial : ℝ) * ((k + 1 - 2 * i).factorial : ℝ))) ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    have h4 : (2 : ℝ) ^ (k + 1 - 2 * i) ≠ 0 := pow_ne_zero _ two_ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4

/-- Eventual nonvanishing: whenever `l ≤ k` and `k - l` is even, `chebyshevMeanCoeff l k n ≠ 0`
for all sufficiently large $n$. -/
theorem chebyshevMeanCoeff_ne_zero_eventually {l k : ℕ} (hlk : l ≤ k) (heven : Even (k - l)) :
    ∀ᶠ n in atTop, chebyshevMeanCoeff l k n ≠ 0 := by
  have hne : (Polynomial.Chebyshev.T ℝ k).coeff l ≠ 0 := coeff_T_ne_zero_of_even hlk heven
  have hev := (tendsto_fourierLevelProj_chebyshevMeanSum l k).eventually_ne hne
  filter_upwards [hev, eventually_ge_atTop 1] with n hproj hn hzero
  rw [fourierLevelProj_chebyshevMeanSum_false l k hn, hzero, mul_zero] at hproj
  exact hproj rfl

end ChebyshevMean

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Active non-vacuity witness at `k = 2, n = 4, l = 2`: the level-$2$ projection at all-`false`
equals `3 / 2`, the common Fourier coefficient equals `1 / 4 ≠ 0`, the limiting Chebyshev
coefficient is `2`, and the $O(1 / n)$ discrepancy equals `1 / 2`. -/
theorem chebyshevMeanSum_two_four_witness :
    fourierLevelProj 2 (chebyshevMeanSum 2 4) (fun _ ↦ false) = 3 / 2 ∧
      chebyshevMeanCoeff 2 2 4 = 1 / 4 ∧
      (Polynomial.Chebyshev.T ℝ 2).coeff 2 = 2 ∧
      |fourierLevelProj 2 (chebyshevMeanSum 2 4) (fun _ ↦ false) -
        (Polynomial.Chebyshev.T ℝ 2).coeff 2| = 1 / 2 := by
  have hsum : chebyshevMeanSum 2 4 =
      fun x ↦ (1 / 8 : ℝ) * rademacherSum 4 x ^ 2 - (1 : ℝ) := by
    ext x
    rw [chebyshevMeanSum_def, show ((2 : ℕ) : ℤ) = 2 by rfl, Polynomial.Chebyshev.T_two]
    simp
    ring
  have hproj : fourierLevelProj 2 (chebyshevMeanSum 2 4) (fun _ ↦ false) = 3 / 2 := by
    rw [hsum, show (fun x : Ω[Fin 4] ↦ (1 / 8 : ℝ) * rademacherSum 4 x ^ 2 - (1 : ℝ)) =
        fun x ↦ (1 / 8 : ℝ) * rademacherSum 4 x ^ 2 + (-1 : ℝ) from funext fun _ ↦ by ring]
    rw [fourierLevelProj_def]
    have hadd : ∀ S : Finset (Fin 4),
        fourierCoeff (fun x ↦ (1 / 8 : ℝ) * rademacherSum 4 x ^ 2 + (-1 : ℝ)) S =
          (1 / 8 : ℝ) * fourierCoeff (fun x ↦ rademacherSum 4 x ^ 2) S +
            fourierCoeff (fun _ ↦ (-1 : ℝ)) S := fun S ↦ by
      rw [fourierCoeff_add, fourierCoeff_smul]
    simp_rw [walshChar_false, mul_one, hadd, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hc0 : ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        fourierCoeff (fun _ : Ω[Fin 4] ↦ (-1 : ℝ)) S = 0 := by
      simpa [fourierLevelProj_def, walshChar_false] using
        fourierLevelProj_const_of_ne (ι := Fin 4) (l := 2) (by decide) (-1)
    have hp2 : ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        fourierCoeff (fun x : Ω[Fin 4] ↦ rademacherSum 4 x ^ 2) S = 12 := by
      have hfl := fourierLevelProj_rademacherSum_pow_false 2 4 2
      rw [fourierLevelProj_def] at hfl
      simp_rw [walshChar_false, mul_one] at hfl
      rw [hfl, card_filter_card_oddMultFinset_self]
      norm_num [Nat.descFactorial_succ]
    rw [hp2, hc0]
    norm_num
  have hcoeff : chebyshevMeanCoeff 2 2 4 = 1 / 4 := by
    have hfl := fourierLevelProj_chebyshevMeanSum_false 2 2 (n := 4) (by decide)
    rw [hproj] at hfl
    have hch : (Nat.choose 4 2 : ℝ) = 6 := by exact_mod_cast (by decide : Nat.choose 4 2 = 6)
    rw [hch] at hfl
    linarith
  have hT2 : (Polynomial.Chebyshev.T ℝ 2).coeff 2 = 2 := by
    rw [Polynomial.Chebyshev.T_two]
    simp [Polynomial.coeff_one]
  refine ⟨hproj, hcoeff, hT2, ?_⟩
  rw [hproj, hT2]
  norm_num

/-- Sharpness witness for the `1 ≤ n` hypothesis in `chebyshevMeanSum_false`: at `k = 1, n = 0`,
`chebyshevMeanSum 1 0 (fun _ ↦ false) = 0 ≠ 1`. -/
theorem chebyshevMeanSum_one_zero_false_ne_one :
    chebyshevMeanSum 1 0 (fun _ ↦ false) ≠ 1 := by
  simp

end Witnesses

end BooleanFunction
