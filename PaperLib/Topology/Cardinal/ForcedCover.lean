module

public import PaperLib.Topology.Cardinal.OmegaOneFree
public import Mathlib.Order.CompleteBooleanAlgebra

import Mathlib.Order.Zorn

/-!
# Boolean-Valued Cover Mixing, Compact Interval Separation, and Regressive Fibers on $\omega_1$

This module provides standard Lean axioms infrastructure in complete Boolean algebras and on the
countable ordinal space `(Ordinal.omega 1 : Ordinal.{u}).ToType` supporting the unified
Dow–Balogh two-step proper forcing theory:

1. **Order-neighborhood dichotomy and Boolean compactness of closed intervals in $\omega_1$**:
   - `PaperLib.Topology.Cardinal.mem_open_omegaOne_cases`: every point $\delta$ in an open subset
     $W \subseteq \omega_1$ is either minimal or admits $\gamma < \delta$ with
     $(\gamma, \delta] \subseteq W$.
   - `PaperLib.Topology.Cardinal.bvCompact_Icc_omegaOne` and
     `PaperLib.Topology.Cardinal.bvCompact_Iic_omegaOne`: absolute Boolean compactness of closed
     intervals $[a, \delta]$ and $[0, \delta]$ under any ground-base continuous Boolean-valued map
     $e : \omega_1 \to X \to B$.
2. **Maximal-principle mixing for non-compact ground-open covers**:
   - `PaperLib.Topology.Cardinal.exists_open_cover_of_bvCompact_eq_bot`: in any complete Boolean
     algebra $B$, whenever the Boolean compactness truth value of a ground space $X$ equals $\bot$,
     a maximal antichain mixing construction yields a single ground-open cover $u : \mathcal{P}(X)
     \to B$ with cover value $\top$ and finite-subcover value $\bot$.
3. **Automatic Hausdorff topological embedding of cover-escaping forced injections**:
   - `PaperLib.Topology.Cardinal.exists_subspace_open_of_continuousInj_escaping`: every forced
     continuous injective $u$-escaping map $e : \omega_1 \to X \to B$ into a Hausdorff ground space
     $X$ satisfies Boolean subspace-openness for every open subset $V \subseteq \omega_1$.
4. **Fodor's unbounded-fiber theorem on $\omega_1$**:
   - `PaperLib.Topology.Cardinal.exists_unbounded_fiber_of_regressive_omegaOne`: every regressive
     function on non-minimal elements of $\omega_1$ admits an unbounded fiber.

All results in this module hold under standard Lean axioms.

## Main results

- `PaperLib.Topology.Cardinal.mem_open_omegaOne_cases`
- `PaperLib.Topology.Cardinal.bvCompact_Icc_omegaOne`
- `PaperLib.Topology.Cardinal.bvCompact_Iic_omegaOne`
- `PaperLib.Topology.Cardinal.exists_open_cover_of_bvCompact_eq_bot`
- `PaperLib.Topology.Cardinal.exists_subspace_open_of_continuousInj_escaping`
- `PaperLib.Topology.Cardinal.exists_unbounded_fiber_of_regressive_omegaOne`

## References

- K. Kunen, *Set Theory: An Introduction to Independence Proofs*, Studies in Logic and the
  Foundations of Mathematics 102, North-Holland, 1980, DOI: `10.1016/s0049-237x(08)x7037-5`.
- R. Engelking, *General Topology*, Heldermann Verlag, 1989, ISBN `3-88538-006-4`.
- A. Dow, *An introduction to applications of elementary submodels to topology*, Topology Proc. 13
  (1988), no. 1, 17–72 [MR1031969, Zbl 0696.03024].
- Z. T. Balogh, *On compact Hausdorff spaces of countable tightness*, Proc. Amer. Math. Soc. 105
  (1989), no. 3, 755–764, DOI: `10.1090/s0002-9939-1989-0930252-6` [MR0930252].
-/

public section

namespace PaperLib.Topology.Cardinal

universe u

section OmegaOneCompactness

/-- Every point `δ` in an open subset `W` of `(Ordinal.omega 1 : Ordinal.{u}).ToType` is either the
least element of `ω₁` or admits `γ < δ` with `Set.Ioc γ δ ⊆ W`. -/
theorem mem_open_omegaOne_cases {W : Set (Ordinal.omega 1 : Ordinal.{u}).ToType}
    (hWo : IsOpen W) {δ : (Ordinal.omega 1 : Ordinal.{u}).ToType} (hδ : δ ∈ W) :
    (∀ β ≤ δ, β = δ) ∨ ∃ γ < δ, Set.Ioc γ δ ⊆ W := by
  by_cases hmin : ∀ β ≤ δ, β = δ
  · exact Or.inl hmin
  · push Not at hmin
    obtain ⟨β₀, hβ₀_le, hβ₀_ne⟩ := hmin
    have hβ₀_lt : β₀ < δ := lt_of_le_of_ne hβ₀_le hβ₀_ne
    let hhomeo : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ≃ₜ
        (Ordinal.omega 1 : Ordinal.{u}).ToType := Shrink.homeomorph _
    have hEq_homeo : ∀ x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}),
        hhomeo x = Ordinal.ToType.mk x := fun _ ↦ rfl
    let δ₀ := Ordinal.ToType.toOrd δ
    let β₀' := Ordinal.ToType.toOrd β₀
    have hlt_ord : β₀'.val < δ₀.val :=
      Subtype.mk_lt_mk.mp (Ordinal.ToType.mk.symm.lt_iff_lt.mpr hβ₀_lt)
    have hδ_pre : δ₀ ∈ hhomeo ⁻¹' W := by
      change hhomeo δ₀ ∈ W
      rw [hEq_homeo]
      exact (Ordinal.ToType.mk.apply_symm_apply δ).symm ▸ hδ
    obtain ⟨O, hOo, hOpre⟩ := isOpen_induced_iff.mp (hWo.preimage hhomeo.continuous)
    have hδO : δ₀.val ∈ O := by
      have : δ₀ ∈ (Subtype.val : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → _) ⁻¹' O :=
        hOpre ▸ hδ_pre
      exact this
    obtain ⟨l, u, ⟨hlδ, hδu⟩, hIoo⟩ :=
      (mem_nhds_iff_exists_Ioo_subset' ⟨β₀'.val, hlt_ord⟩
        ⟨Order.succ δ₀.val, Order.lt_succ δ₀.val⟩).mp (hOo.mem_nhds hδO)
    let γ : (Ordinal.omega 1 : Ordinal.{u}).ToType :=
      Ordinal.ToType.mk ⟨l, hlδ.trans δ₀.property⟩
    have hγ_lt : γ < δ := by
      rw [← Ordinal.ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply]
      exact Subtype.mk_lt_mk.mpr hlδ
    refine Or.inr ⟨γ, hγ_lt, fun β ⟨hγβ, hβδ⟩ ↦ ?_⟩
    let β' := Ordinal.ToType.toOrd β
    have hlβ : l < β'.val := by
      have h1 := Ordinal.ToType.mk.symm.lt_iff_lt.mpr hγβ
      rw [OrderIso.symm_apply_apply] at h1
      exact Subtype.mk_lt_mk.mp h1
    have hβu : β'.val < u :=
      (Subtype.mk_le_mk.mp (Ordinal.ToType.mk.symm.le_iff_le.mpr hβδ)).trans_lt hδu
    have hβO : β' ∈ (Subtype.val : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → _) ⁻¹' O :=
      hIoo ⟨hlβ, hβu⟩
    have hβ_pre : β' ∈ hhomeo ⁻¹' W := hOpre ▸ hβO
    have hβW : Ordinal.ToType.mk β' ∈ W := by
      change hhomeo β' ∈ W at hβ_pre
      rwa [hEq_homeo] at hβ_pre
    exact (Ordinal.ToType.mk.apply_symm_apply β) ▸ hβW

/-- **Absolute Boolean Compactness of Closed Intervals $[a, \delta] \subseteq \omega_1$**: for any
complete Boolean algebra `B`, ground topological space `X`, ground-base continuous map
`e : ω₁ → X → B`, family of ground opens `U_of : ι → Set X`, weights `u : ι → B`, and ordinals
`a, δ ∈ ω₁`, the Boolean truth value that `u` covers `e([a, δ])` lies below the truth value that
some finite subfamily covers `e([a, δ])`. -/
theorem bvCompact_Icc_omegaOne {B : Type*} [CompleteBooleanAlgebra B]
    {X : Type*} [TopologicalSpace X]
    {e : (Ordinal.omega 1 : Ordinal.{u}).ToType → X → B}
    (hcont : ∀ U : Set X, IsOpen U → ∀ y : (Ordinal.omega 1 : Ordinal.{u}).ToType,
      sSup ((e y) '' U) ≤
        sSup ((fun V : {V : Set (Ordinal.omega 1 : Ordinal.{u}).ToType // IsOpen V} ↦
          sInf ((fun y' ↦ sSup ((e y') '' U)) '' V.val)) '' {V | y ∈ V.val}))
    {ι : Type*} (U_of : ι → Set X) (hUo : ∀ i, IsOpen (U_of i)) (u : ι → B)
    (a δ : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    sInf ((fun β ↦ sSup (Set.range fun i : ι ↦ u i ⊓ sSup ((e β) '' U_of i))) '' Set.Icc a δ) ≤
      sSup (Set.range fun ℱ : Finset ι ↦
        sInf ((fun β ↦ ⨆ i ∈ ℱ, u i ⊓ sSup ((e β) '' U_of i)) '' Set.Icc a δ)) := by
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let covAt : Ω → B := fun β ↦ sSup (Set.range fun i : ι ↦ u i ⊓ sSup ((e β) '' U_of i))
  let finAt : Finset ι → Ω → B := fun ℱ β ↦ ⨆ i ∈ ℱ, u i ⊓ sSup ((e β) '' U_of i)
  refine WellFounded.induction
    (C := fun δ : Ω ↦
      sInf (covAt '' Set.Icc a δ) ≤
        sSup (Set.range fun ℱ : Finset ι ↦ sInf (finAt ℱ '' Set.Icc a δ)))
    wellFounded_lt δ fun δ ih ↦ ?_
  classical
  by_cases haδ : a ≤ δ
  · have hb_δ : sInf (covAt '' Set.Icc a δ) ≤ covAt δ :=
      sInf_le (Set.mem_image_of_mem covAt ⟨haδ, le_rfl⟩)
    have hb_eq : sInf (covAt '' Set.Icc a δ) =
        ⨆ i : ι, sInf (covAt '' Set.Icc a δ) ⊓ (u i ⊓ sSup ((e δ) '' U_of i)) := by
      calc
        sInf (covAt '' Set.Icc a δ) = sInf (covAt '' Set.Icc a δ) ⊓ covAt δ :=
          (inf_of_le_left hb_δ).symm
        _ = sInf (covAt '' Set.Icc a δ) ⊓ (⨆ i : ι, u i ⊓ sSup ((e δ) '' U_of i)) := by
          dsimp only [covAt]; rw [sSup_range]
        _ = ⨆ i : ι, sInf (covAt '' Set.Icc a δ) ⊓ (u i ⊓ sSup ((e δ) '' U_of i)) := by
          rw [inf_iSup_eq]
    rw [hb_eq]
    refine iSup_le fun i ↦ ?_
    let b := sInf (covAt '' Set.Icc a δ)
    have hcont_i := inf_le_inf_left (b ⊓ u i) (hcont (U_of i) (hUo i) δ)
    change b ⊓ (u i ⊓ sSup ((e δ) '' U_of i)) ≤ _
    rw [← inf_assoc]
    refine hcont_i.trans ?_
    rw [inf_sSup_eq]
    refine iSup₂_le ?_
    rintro _ ⟨W, hδW, rfl⟩
    let d := (b ⊓ u i) ⊓ sInf ((fun y' : Ω ↦ sSup ((e y') '' U_of i)) '' W.val)
    have hd_W : ∀ β ∈ W.val, d ≤ u i ⊓ sSup ((e β) '' U_of i) := fun β hβW ↦
      le_inf (inf_le_left.trans inf_le_right)
        (inf_le_right.trans (sInf_le (Set.mem_image_of_mem _ hβW)))
    rcases mem_open_omegaOne_cases W.property hδW with hmin | ⟨γ, hγδ, hIoc⟩
    · refine le_trans ?_ (le_sSup (Set.mem_range_self ({i} : Finset ι)))
      refine le_sInf ?_
      rintro _ ⟨β, ⟨_, hβδ⟩, rfl⟩
      have hβ_eq : β = δ := hmin β hβδ
      subst hβ_eq
      simpa [finAt] using hd_W β hδW
    · by_cases hγa : γ < a
      · refine le_trans ?_ (le_sSup (Set.mem_range_self ({i} : Finset ι)))
        refine le_sInf ?_
        rintro _ ⟨β, ⟨haβ, hβδ⟩, rfl⟩
        simpa [finAt] using hd_W β (hIoc ⟨hγa.trans_le haβ, hβδ⟩)
      · have hb_γ : b ≤ sInf (covAt '' Set.Icc a γ) :=
          sInf_le_sInf (Set.image_mono (Set.Icc_subset_Icc_right hγδ.le))
        have hd_γ : d ≤ sSup (Set.range fun ℱ₀ : Finset ι ↦ sInf (finAt ℱ₀ '' Set.Icc a γ)) :=
          (inf_le_left.trans inf_le_left).trans (hb_γ.trans (ih γ hγδ))
        have hd_eq : d = ⨆ ℱ₀ : Finset ι, d ⊓ sInf (finAt ℱ₀ '' Set.Icc a γ) := by
          calc
            d = d ⊓ sSup (Set.range fun ℱ₀ : Finset ι ↦ sInf (finAt ℱ₀ '' Set.Icc a γ)) :=
              (inf_of_le_left hd_γ).symm
            _ = d ⊓ (⨆ ℱ₀ : Finset ι, sInf (finAt ℱ₀ '' Set.Icc a γ)) := by rw [sSup_range]
            _ = ⨆ ℱ₀ : Finset ι, d ⊓ sInf (finAt ℱ₀ '' Set.Icc a γ) := by rw [inf_iSup_eq]
        change d ≤ _
        rw [hd_eq]
        refine iSup_le fun ℱ₀ ↦ ?_
        refine le_trans ?_ (le_sSup (Set.mem_range_self (insert i ℱ₀)))
        refine le_sInf ?_
        rintro _ ⟨β, ⟨haβ, hβδ⟩, rfl⟩
        rcases le_or_gt β γ with hβγ | hγβ
        · refine inf_le_right.trans
            ((sInf_le (Set.mem_image_of_mem _ (⟨haβ, hβγ⟩ : β ∈ Set.Icc a γ))).trans ?_)
          exact biSup_mono (Finset.subset_insert i ℱ₀)
        · refine inf_le_left.trans ((hd_W β (hIoc ⟨hγβ, hβδ⟩)).trans ?_)
          exact le_biSup (fun j ↦ u j ⊓ sSup ((e β) '' U_of j)) (Finset.mem_insert_self i ℱ₀)
  · refine le_trans le_top (le_sSup (Set.mem_range_self (∅ : Finset ι)) |>.trans' ?_)
    refine le_sInf ?_
    rintro _ ⟨β, ⟨haβ, hβδ⟩, rfl⟩
    exact False.elim (haδ (haβ.trans hβδ))

/-- **Absolute Boolean Compactness of Closed Initial Segments $[0, \delta] \subseteq \omega_1$**. -/
theorem bvCompact_Iic_omegaOne {B : Type*} [CompleteBooleanAlgebra B]
    {X : Type*} [TopologicalSpace X]
    {e : (Ordinal.omega 1 : Ordinal.{u}).ToType → X → B}
    (hcont : ∀ U : Set X, IsOpen U → ∀ y : (Ordinal.omega 1 : Ordinal.{u}).ToType,
      sSup ((e y) '' U) ≤
        sSup ((fun V : {V : Set (Ordinal.omega 1 : Ordinal.{u}).ToType // IsOpen V} ↦
          sInf ((fun y' ↦ sSup ((e y') '' U)) '' V.val)) '' {V | y ∈ V.val}))
    {ι : Type*} (U_of : ι → Set X) (hUo : ∀ i, IsOpen (U_of i)) (u : ι → B)
    (δ : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    sInf ((fun β ↦ sSup (Set.range fun i : ι ↦ u i ⊓ sSup ((e β) '' U_of i))) '' Set.Iic δ) ≤
      sSup (Set.range fun ℱ : Finset ι ↦
        sInf ((fun β ↦ ⨆ i ∈ ℱ, u i ⊓ sSup ((e β) '' U_of i)) '' Set.Iic δ)) := by
  let a₀ : (Ordinal.omega 1 : Ordinal.{u}).ToType := Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩
  have hIcc : Set.Icc a₀ δ = Set.Iic δ := by
    ext β
    simp only [Set.mem_Icc, Set.mem_Iic, and_iff_right_iff_imp]
    intro _
    rw [← Ordinal.ToType.mk.symm.le_iff_le]
    simp only [a₀, OrderIso.symm_apply_apply]
    exact Subtype.mk_le_mk.mpr zero_le
  simpa only [hIcc] using bvCompact_Icc_omegaOne hcont U_of hUo u a₀ δ

end OmegaOneCompactness

section CoverMixing

private lemma le_of_inf_compl_eq_bot {B : Type*} [BooleanAlgebra B] {a b : B}
    (h : a ⊓ bᶜ = ⊥) : a ≤ b := by
  calc
    a = a ⊓ (b ⊔ bᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
    _ = (a ⊓ b) ⊔ (a ⊓ bᶜ) := inf_sup_left a b bᶜ
    _ = a ⊓ b := by rw [h, sup_bot_eq]
    _ ≤ b := inf_le_right

private lemma le_compl_of_inf_eq_bot {B : Type*} [BooleanAlgebra B] {a b : B}
    (h : a ⊓ b = ⊥) : a ≤ bᶜ := by
  calc
    a = a ⊓ (b ⊔ bᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
    _ = (a ⊓ b) ⊔ (a ⊓ bᶜ) := inf_sup_left a b bᶜ
    _ = a ⊓ bᶜ := by rw [h, bot_sup_eq]
    _ ≤ bᶜ := inf_le_right

/-- **Maximal-Principle Mixing for Non-Compact Ground-Open Covers**: in any complete Boolean
algebra `B` and topological space `X`, if the Boolean compactness value equals `⊥`, then there
exists a single ground-open cover `u : Set X → B` whose cover value is `⊤` and whose
finite-subcover value is `⊥`. -/
theorem exists_open_cover_of_bvCompact_eq_bot {B : Type*} [CompleteBooleanAlgebra B]
    {X : Type*} [TopologicalSpace X]
    (hbot :
      sInf (Set.range fun u : Set X → B ↦
        (sInf ((fun U : Set X ↦ (u U)ᶜ) '' {U | ¬ IsOpen U}) ⊓
          sInf (Set.range fun x : X ↦ sSup (u '' {U : Set X | IsOpen U ∧ x ∈ U}))) ⇨
        sSup ((fun ℱ : Finset (Set X) ↦ sInf (u '' (ℱ : Set (Set X)))) ''
          {ℱ : Finset (Set X) | ⋃ U ∈ ℱ, U = Set.univ})) = ⊥) :
    ∃ u : Set X → B,
      (sInf ((fun U : Set X ↦ (u U)ᶜ) '' {U | ¬ IsOpen U}) ⊓
        sInf (Set.range fun x : X ↦ sSup (u '' {U : Set X | IsOpen U ∧ x ∈ U}))) = ⊤ ∧
      sSup ((fun ℱ : Finset (Set X) ↦ sInf (u '' (ℱ : Set (Set X)))) ''
        {ℱ : Finset (Set X) | ⋃ U ∈ ℱ, U = Set.univ}) = ⊥ := by
  let cov : (Set X → B) → B := fun u ↦
    sInf ((fun U : Set X ↦ (u U)ᶜ) '' {U | ¬ IsOpen U}) ⊓
      sInf (Set.range fun x : X ↦ sSup (u '' {U : Set X | IsOpen U ∧ x ∈ U}))
  let fin : (Set X → B) → B := fun u ↦
    sSup ((fun ℱ : Finset (Set X) ↦ sInf (u '' (ℱ : Set (Set X)))) ''
      {ℱ : Finset (Set X) | ⋃ U ∈ ℱ, U = Set.univ})
  let S : Set B := {a : B | a ≠ ⊥ ∧ ∃ u : Set X → B, a ≤ cov u ∧ a ⊓ fin u = ⊥}
  have hS_dense : ∀ b : B, b ≠ ⊥ → ∃ a ∈ S, a ≤ b := fun b hb ↦ by
    have hnot_all : ¬ ∀ u : Set X → B, b ≤ cov u ⇨ fin u := by
      intro hall
      have hle : b ≤ ⊥ := hbot ▸ le_sInf (by rintro _ ⟨u, rfl⟩; exact hall u)
      exact hb (le_bot_iff.mp hle)
    push Not at hnot_all
    obtain ⟨u, hu⟩ := hnot_all
    let a : B := b ⊓ cov u ⊓ (fin u)ᶜ
    have ha_ne : a ≠ ⊥ := by
      intro ha0
      apply hu
      rw [le_himp_iff]
      exact le_of_inf_compl_eq_bot ha0
    refine ⟨a, ⟨ha_ne, u, inf_le_left.trans inf_le_right, ?_⟩, inf_le_left.trans inf_le_left⟩
    rw [inf_assoc]
    exact le_bot_iff.mp (inf_le_right.trans_eq compl_inf_eq_bot)
  let 𝒜 : Set (Set B) :=
    {A : Set B | A ⊆ S ∧ ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → a₁ ⊓ a₂ = ⊥}
  have hchain : ∀ c ⊆ 𝒜, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒜, ∀ A ∈ c, A ⊆ ub := fun c hc hch ↦ by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun A hA ↦ Set.subset_sUnion_of_mem hA⟩
    · rintro a ⟨A, hAc, haA⟩
      exact (hc hAc).1 haA
    · rintro a₁ ⟨A₁, hA₁c, ha₁⟩ a₂ ⟨A₂, hA₂c, ha₂⟩ hne
      rcases hch.total hA₁c hA₂c with hsub | hsub
      · exact (hc hA₂c).2 a₁ (hsub ha₁) a₂ ha₂ hne
      · exact (hc hA₁c).2 a₁ ha₁ a₂ (hsub ha₂) hne
  obtain ⟨A, hA𝒜, hAmax⟩ := zorn_subset 𝒜 hchain
  have hsSupA : sSup A = ⊤ := by
    by_contra hne
    have hcb : (sSup A)ᶜ ≠ ⊥ := fun h0 ↦
      hne (by simpa only [compl_compl, compl_bot] using congrArg (·ᶜ) h0)
    obtain ⟨a, haS, hac⟩ := hS_dense (sSup A)ᶜ hcb
    have hdisj : ∀ a' ∈ A, a ⊓ a' = ⊥ := fun a' ha' ↦
      le_bot_iff.mp ((inf_le_inf hac (le_sSup ha')).trans_eq compl_inf_eq_bot)
    have ha_notMem : a ∉ A := fun haA ↦ haS.1 (by simpa only [inf_idem] using hdisj a haA)
    have hA' : insert a A ∈ 𝒜 := by
      refine ⟨Set.insert_subset haS hA𝒜.1, fun x hx y hy hxy ↦ ?_⟩
      rcases hx with rfl | hxA <;> rcases hy with rfl | hyA
      · exact (hxy rfl).elim
      · exact hdisj y hyA
      · rw [inf_comm]; exact hdisj x hxA
      · exact hA𝒜.2 x hxA y hyA hxy
    have hsub := hAmax hA' (Set.subset_insert a A)
    exact ha_notMem (hsub (Set.mem_insert a A))
  choose u_of hcov_of hfin_of using fun a : A ↦ (hA𝒜.1 a.property).2
  let u : Set X → B := fun U ↦ ⨆ a : A, a.val ⊓ u_of a U
  have ha_inf : ∀ (a : A) (U : Set X), a.val ⊓ u U = a.val ⊓ u_of a U := fun a U ↦ by
    dsimp only [u]
    rw [inf_iSup_eq]
    refine le_antisymm (iSup_le fun b ↦ ?_) (le_iSup_of_le a (by rw [← inf_assoc, inf_idem]))
    by_cases hab : a = b
    · subst hab; rw [← inf_assoc, inf_idem]
    · have hne : a.val ≠ b.val := fun h ↦ hab (Subtype.ext h)
      rw [← inf_assoc, hA𝒜.2 a.val a.property b.val b.property hne, bot_inf_eq]
      exact bot_le
  refine ⟨u, ?_, ?_⟩
  · refine top_le_iff.mp (hsSupA ▸ sSup_le fun a haA ↦ ?_)
    let a' : A := ⟨a, haA⟩
    refine le_inf (le_sInf ?_) (le_sInf ?_)
    · rintro _ ⟨U, hUno, rfl⟩
      refine le_compl_of_inf_eq_bot ?_
      rw [ha_inf a' U]
      have hle : a'.val ≤ (u_of a' U)ᶜ :=
        (hcov_of a').trans (inf_le_left.trans (sInf_le ⟨U, hUno, rfl⟩))
      exact le_bot_iff.mp ((inf_le_inf_right _ hle).trans_eq compl_inf_eq_bot)
    · rintro _ ⟨x, rfl⟩
      have hle : a'.val ≤ sSup (u_of a' '' {U : Set X | IsOpen U ∧ x ∈ U}) :=
        (hcov_of a').trans (inf_le_right.trans (sInf_le ⟨x, rfl⟩))
      calc
        a'.val = a'.val ⊓ sSup (u_of a' '' {U : Set X | IsOpen U ∧ x ∈ U}) :=
          (inf_of_le_left hle).symm
        _ = ⨆ U ∈ {U : Set X | IsOpen U ∧ x ∈ U}, a'.val ⊓ u_of a' U := by
          rw [sSup_image, inf_iSup_eq]
          refine iSup_congr fun U ↦ ?_
          rw [inf_iSup_eq]
        _ = ⨆ U ∈ {U : Set X | IsOpen U ∧ x ∈ U}, a'.val ⊓ u U := by
          refine iSup_congr fun U ↦ iSup_congr fun _ ↦ (ha_inf a' U).symm
        _ ≤ sSup (u '' {U : Set X | IsOpen U ∧ x ∈ U}) := by
          refine iSup₂_le fun U hU ↦ inf_le_right.trans (le_sSup ⟨U, hU, rfl⟩)
  · have hstep : ∀ a : A, a.val ⊓ fin u = ⊥ := fun a ↦ by
      dsimp only [fin]
      rw [sSup_image, inf_iSup_eq, iSup_eq_bot]
      intro ℱ
      rw [inf_iSup_eq, iSup_eq_bot]
      intro hℱcov
      have hle_sInf : a.val ⊓ sInf (u '' (ℱ : Set (Set X))) ≤
          a.val ⊓ sInf (u_of a '' (ℱ : Set (Set X))) := by
        refine le_inf inf_le_left (le_sInf ?_)
        rintro _ ⟨U, hUℱ, rfl⟩
        calc
          a.val ⊓ sInf (u '' (ℱ : Set (Set X))) ≤ a.val ⊓ u U :=
            inf_le_inf_left _ (sInf_le ⟨U, hUℱ, rfl⟩)
          _ = a.val ⊓ u_of a U := ha_inf a U
          _ ≤ u_of a U := inf_le_right
      have hmem : sInf (u_of a '' (ℱ : Set (Set X))) ≤ fin (u_of a) :=
        le_sSup (Set.mem_image_of_mem
          (fun 𝒢 : Finset (Set X) ↦ sInf (u_of a '' (𝒢 : Set (Set X)))) hℱcov)
      exact le_bot_iff.mp (hle_sInf.trans ((inf_le_inf_left _ hmem).trans_eq (hfin_of a)))
    calc
      fin u = sSup A ⊓ fin u := by rw [hsSupA, top_inf_eq]
      _ = ⨆ a ∈ A, a ⊓ fin u := by rw [sSup_inf_eq]
      _ = ⊥ := by
        rw [iSup_eq_bot]
        intro a
        rw [iSup_eq_bot]
        intro haA
        exact hstep ⟨a, haA⟩

end CoverMixing

section HausdorffEmbedding

private lemma inf_sSup_image_eq_sSup_inter {B : Type*} [CompleteBooleanAlgebra B]
    {X : Type*} {f : X → B}
    (hsingle : ∀ ⦃x₁ x₂ : X⦄, x₁ ≠ x₂ → f x₁ ⊓ f x₂ = ⊥) (U₁ U₂ : Set X) :
    sSup (f '' U₁) ⊓ sSup (f '' U₂) = sSup (f '' (U₁ ∩ U₂)) := by
  refine le_antisymm ?_ (le_inf (sSup_le_sSup (Set.image_mono Set.inter_subset_left))
    (sSup_le_sSup (Set.image_mono Set.inter_subset_right)))
  rw [sSup_image, sSup_image, iSup_inf_eq]
  refine iSup_le fun x₁ ↦ ?_
  rw [iSup_inf_eq]
  refine iSup_le fun hx₁ ↦ ?_
  rw [inf_iSup_eq]
  refine iSup_le fun x₂ ↦ ?_
  rw [inf_iSup_eq]
  refine iSup_le fun hx₂ ↦ ?_
  by_cases hEq : x₁ = x₂
  · subst hEq
    exact inf_le_left.trans (le_sSup ⟨x₁, ⟨hx₁, hx₂⟩, rfl⟩)
  · exact (hsingle hEq).le.trans bot_le

private lemma bvSep_Icc_of_t2 {B : Type*} [CompleteBooleanAlgebra B]
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {e : (Ordinal.omega 1 : Ordinal.{u}).ToType → X → B}
    (hsingle : ∀ (y : (Ordinal.omega 1 : Ordinal.{u}).ToType) ⦃x₁ x₂ : X⦄,
      x₁ ≠ x₂ → e y x₁ ⊓ e y x₂ = ⊥)
    (htot : ∀ y : (Ordinal.omega 1 : Ordinal.{u}).ToType, sSup (Set.range (e y)) = ⊤)
    (hinj : ∀ ⦃y₁ y₂ : (Ordinal.omega 1 : Ordinal.{u}).ToType⦄ (x : X),
      y₁ ≠ y₂ → e y₁ x ⊓ e y₂ x = ⊥)
    (hcont : ∀ U : Set X, IsOpen U → ∀ y : (Ordinal.omega 1 : Ordinal.{u}).ToType,
      sSup ((e y) '' U) ≤
        sSup ((fun V : {V : Set (Ordinal.omega 1 : Ordinal.{u}).ToType // IsOpen V} ↦
          sInf ((fun y' ↦ sSup ((e y') '' U)) '' V.val)) '' {V | y ∈ V.val}))
    {y₀ a b : (Ordinal.omega 1 : Ordinal.{u}).ToType} (hy₀ : y₀ ∉ Set.Icc a b) :
    (⊤ : B) ≤
      ⨆ (U : {U : Set X // IsOpen U}),
        (⨅ y ∈ Set.Icc a b, (sSup ((e y) '' U.val))ᶜ) ⊓ sSup ((e y₀) '' U.val) := by
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let RHS : B :=
    ⨆ (U : {U : Set X // IsOpen U}),
      (⨅ y ∈ Set.Icc a b, (sSup ((e y) '' U.val))ᶜ) ⊓ sSup ((e y₀) '' U.val)
  rw [← htot y₀, sSup_range]
  refine iSup_le fun x₀ ↦ ?_
  let ι := {p : Set X × Set X // IsOpen p.1 ∧ IsOpen p.2 ∧ x₀ ∈ p.1 ∧ Disjoint p.1 p.2}
  have hcov_Icc : e y₀ x₀ ≤
      sInf ((fun y : Ω ↦ sSup (Set.range fun p : ι ↦ (⊤ : B) ⊓ sSup ((e y) '' p.val.2))) ''
        Set.Icc a b) := by
    refine le_sInf ?_
    rintro _ ⟨y, hyIcc, rfl⟩
    have hy_ne : y₀ ≠ y := fun hEq ↦ hy₀ (hEq ▸ hyIcc)
    calc
      e y₀ x₀ = e y₀ x₀ ⊓ sSup (Set.range (e y)) := by rw [htot y, inf_top_eq]
      _ = ⨆ x : X, e y₀ x₀ ⊓ e y x := by rw [sSup_range, inf_iSup_eq]
      _ ≤ sSup (Set.range fun p : ι ↦ (⊤ : B) ⊓ sSup ((e y) '' p.val.2)) := by
        refine iSup_le fun x ↦ ?_
        by_cases hx : x = x₀
        · rw [hx]
          exact (hinj x₀ hy_ne).le.trans bot_le
        · obtain ⟨U₁, U₂, hU₁o, hU₂o, hx₀U₁, hxU₂, hdisj⟩ := t2_separation (Ne.symm hx)
          let p : ι := ⟨(U₁, U₂), hU₁o, hU₂o, hx₀U₁, hdisj⟩
          have hx_le : e y x ≤ sSup ((e y) '' p.val.2) :=
            le_sSup (Set.mem_image_of_mem (e y) hxU₂)
          have hp_le : (⊤ : B) ⊓ sSup ((e y) '' p.val.2) ≤
              sSup (Set.range fun q : ι ↦ (⊤ : B) ⊓ sSup ((e y) '' q.val.2)) :=
            le_sSup ⟨p, rfl⟩
          rw [top_inf_eq] at hp_le
          exact (inf_le_right.trans hx_le).trans hp_le
  have hcomp := hcov_Icc.trans
    (bvCompact_Icc_omegaOne hcont (fun p : ι ↦ p.val.2) (fun p ↦ p.property.2.1) (fun _ ↦
        (⊤ : B)) a b)
  calc
    e y₀ x₀ = e y₀ x₀ ⊓
        sSup (Set.range fun ℱ : Finset ι ↦
          sInf ((fun y : Ω ↦ ⨆ p ∈ ℱ, (⊤ : B) ⊓ sSup ((e y) '' p.val.2)) '' Set.Icc a b)) :=
      (inf_of_le_left hcomp).symm
    _ = ⨆ ℱ : Finset ι,
          e y₀ x₀ ⊓
            sInf ((fun y : Ω ↦ ⨆ p ∈ ℱ, (⊤ : B) ⊓ sSup ((e y) '' p.val.2)) '' Set.Icc a b) := by
      rw [sSup_range, inf_iSup_eq]
    _ ≤ RHS := by
      refine iSup_le fun ℱ ↦ ?_
      let U : Set X := ⋂ p ∈ ℱ, p.val.1
      have hUo : IsOpen U := isOpen_biInter_finset fun p _ ↦ p.property.1
      have hx₀U : x₀ ∈ U := Set.mem_iInter₂.mpr fun p _ ↦ p.property.2.2.1
      refine le_trans ?_ (le_iSup_of_le ⟨U, hUo⟩ le_rfl)
      refine le_inf (le_iInf₂ fun y hyIcc ↦ ?_) (inf_le_left.trans (le_sSup ⟨x₀, hx₀U, rfl⟩))
      refine inf_le_right.trans ((sInf_le (Set.mem_image_of_mem _ hyIcc)).trans ?_)
      refine iSup₂_le fun p hpℱ ↦ ?_
      rw [top_inf_eq]
      refine le_compl_of_inf_eq_bot ?_
      rw [inf_sSup_image_eq_sSup_inter (hsingle y)]
      have hdisj : p.val.2 ∩ U = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz₂, hzU⟩ ↦ ?_
        exact Set.disjoint_left.mp p.property.2.2.2 (Set.mem_iInter₂.mp hzU p hpℱ) hz₂
      simp [hdisj]

/-- **Automatic Subspace-Openness of Cover-Escaping Forced Injections into Hausdorff Spaces**:
in any complete Boolean algebra `B`, if `X` is Hausdorff, `u : Set X → B` has ground-open cover
value `⊤`, and `e : ω₁ → X → B` is single-valued, total, injective, ground-base continuous, and
`u`-escaping, then every open subset `V` of `ω₁` is the Boolean pullback of an extension-open
subset of `X`. -/
theorem exists_subspace_open_of_continuousInj_escaping {B : Type*} [CompleteBooleanAlgebra B]
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {u : Set X → B}
    (hcov :
      sInf ((fun U : Set X ↦ (u U)ᶜ) '' {U | ¬ IsOpen U}) ⊓
        sInf (Set.range fun x : X ↦ sSup (u '' {U : Set X | IsOpen U ∧ x ∈ U})) = ⊤)
    {e : (Ordinal.omega 1 : Ordinal.{u}).ToType → X → B}
    (hsingle : ∀ (y : (Ordinal.omega 1 : Ordinal.{u}).ToType) ⦃x₁ x₂ : X⦄,
      x₁ ≠ x₂ → e y x₁ ⊓ e y x₂ = ⊥)
    (htot : ∀ y : (Ordinal.omega 1 : Ordinal.{u}).ToType, sSup (Set.range (e y)) = ⊤)
    (hinj : ∀ ⦃y₁ y₂ : (Ordinal.omega 1 : Ordinal.{u}).ToType⦄ (x : X),
      y₁ ≠ y₂ → e y₁ x ⊓ e y₂ x = ⊥)
    (hcont : ∀ U : Set X, IsOpen U → ∀ y : (Ordinal.omega 1 : Ordinal.{u}).ToType,
      sSup ((e y) '' U) ≤
        sSup ((fun V : {V : Set (Ordinal.omega 1 : Ordinal.{u}).ToType // IsOpen V} ↦
          sInf ((fun y' ↦ sSup ((e y') '' U)) '' V.val)) '' {V | y ∈ V.val}))
    (hesc : ∀ U : Set X, u U ≤
      ⨆ β : (Ordinal.omega 1 : Ordinal.{u}).ToType,
        ⨅ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (_ : β < α),
          (sSup ((e α) '' U))ᶜ)
    (V : Set (Ordinal.omega 1 : Ordinal.{u}).ToType) (hVo : IsOpen V) :
    ∃ w : {U : Set X // IsOpen U} → B, ∀ y : (Ordinal.omega 1 : Ordinal.{u}).ToType,
      @ite B (y ∈ V) (Classical.propDecidable (y ∈ V)) ⊤ ⊥ =
        sSup (Set.range fun U : {U : Set X // IsOpen U} ↦ w U ⊓ sSup ((e y) '' U.val)) := by
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let w : {U : Set X // IsOpen U} → B := fun U ↦
    ⨅ (y : Ω) (_ : y ∉ V), (sSup ((e y) '' U.val))ᶜ
  refine ⟨w, fun y₀ ↦ ?_⟩
  by_cases hy₀ : y₀ ∈ V
  · simp only [hy₀, ↓reduceIte]
    refine le_antisymm ?_ le_top
    have hfuture : (⊤ : B) ≤
        ⨆ (U₂ : {U : Set X // IsOpen U}),
          (⨅ (y : Ω) (_ : y₀ < y), (sSup ((e y) '' U₂.val))ᶜ) ⊓ sSup ((e y₀) '' U₂.val) := by
      let LHS₂ : B :=
        ⨆ (U₂ : {U : Set X // IsOpen U}),
          (⨅ (y : Ω) (_ : y₀ < y), (sSup ((e y) '' U₂.val))ᶜ) ⊓ sSup ((e y₀) '' U₂.val)
      have hcov_W : (⊤ : B) ≤
          ⨆ (W : {U : Set X // IsOpen U}), u W.val ⊓ sSup ((e y₀) '' W.val) := by
        rw [← htot y₀, sSup_range]
        refine iSup_le fun x₀ ↦ ?_
        have hx₀_cov : (⊤ : B) ≤ sSup (u '' {W : Set X | IsOpen W ∧ x₀ ∈ W}) := by
          rw [← hcov]
          exact inf_le_right.trans (sInf_le ⟨x₀, rfl⟩)
        calc
          e y₀ x₀ = e y₀ x₀ ⊓ sSup (u '' {W : Set X | IsOpen W ∧ x₀ ∈ W}) := by
            rw [top_le_iff.mp hx₀_cov, inf_top_eq]
          _ = ⨆ W ∈ {W : Set X | IsOpen W ∧ x₀ ∈ W}, e y₀ x₀ ⊓ u W := by
            rw [sSup_image, inf_iSup_eq]
            refine iSup_congr fun W ↦ ?_
            rw [inf_iSup_eq]
          _ ≤ ⨆ (W : {U : Set X // IsOpen U}), u W.val ⊓ sSup ((e y₀) '' W.val) := by
            refine iSup₂_le fun W ⟨hWo, hx₀W⟩ ↦ ?_
            exact (le_inf inf_le_right
              (inf_le_left.trans (le_sSup (Set.mem_image_of_mem (e y₀) hx₀W)))).trans
              (le_iSup_of_le ⟨W, hWo⟩ le_rfl)
      refine hcov_W.trans (iSup_le fun W ↦ ?_)
      have h1 : u W.val ⊓ sSup ((e y₀) '' W.val) ≤
          ⨆ γ : Ω, (⨅ (α : Ω) (_ : γ < α), (sSup ((e α) '' W.val))ᶜ) ⊓ sSup ((e y₀) '' W.val) := by
        rw [← iSup_inf_eq]
        exact inf_le_inf_right _ (hesc W.val)
      refine h1.trans (iSup_le fun γ ↦ ?_)
      let bW := (⨅ (α : Ω) (_ : γ < α), (sSup ((e α) '' W.val))ᶜ) ⊓ sSup ((e y₀) '' W.val)
      by_cases hγ : γ ≤ y₀
      · refine le_trans ?_ (le_iSup_of_le W le_rfl)
        refine le_inf (le_iInf₂ fun y hy ↦ ?_) inf_le_right
        exact inf_le_left.trans (iInf₂_le y (hγ.trans_lt hy))
      · have hy₀γ : y₀ < γ := lt_of_not_ge hγ
        let a := Ordinal.omegaOneSucc y₀
        have hy₀_notIcc : y₀ ∉ Set.Icc a γ := fun h ↦
          not_le_of_gt (Ordinal.lt_omegaOneSucc y₀) h.1
        have hsep := bvSep_Icc_of_t2 hsingle htot hinj hcont hy₀_notIcc
        calc
          bW = bW ⊓
              ⨆ (U' : {U : Set X // IsOpen U}),
                (⨅ y ∈ Set.Icc a γ, (sSup ((e y) '' U'.val))ᶜ) ⊓ sSup ((e y₀) '' U'.val) := by
            rw [top_le_iff.mp hsep, inf_top_eq]
          _ = ⨆ (U' : {U : Set X // IsOpen U}),
                bW ⊓ ((⨅ y ∈ Set.Icc a γ, (sSup ((e y) '' U'.val))ᶜ) ⊓ sSup
                    ((e y₀) '' U'.val)) := by
            rw [inf_iSup_eq]
          _ ≤ LHS₂ := by
            refine iSup_le fun U' ↦ ?_
            let U₂ : {U : Set X // IsOpen U} := ⟨W.val ∩ U'.val, W.property.inter U'.property⟩
            refine le_trans ?_ (le_iSup_of_le U₂ le_rfl)
            refine le_inf (le_iInf₂ fun y hy ↦ ?_) ?_
            · rcases le_or_gt y γ with hyγ | hγy
              · have hyIcc : y ∈ Set.Icc a γ := ⟨Ordinal.omegaOneSucc_le_iff.mpr hy, hyγ⟩
                refine inf_le_right.trans (inf_le_left.trans ((iInf₂_le y hyIcc).trans ?_))
                exact compl_le_compl (sSup_le_sSup (Set.image_mono Set.inter_subset_right))
              · refine inf_le_left.trans (inf_le_left.trans ((iInf₂_le y hγy).trans ?_))
                exact compl_le_compl (sSup_le_sSup (Set.image_mono Set.inter_subset_left))
            · rw [← inf_sSup_image_eq_sSup_inter (hsingle y₀)]
              exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
    rcases mem_open_omegaOne_cases hVo hy₀ with hmin | ⟨γ₀, hγ₀y₀, hIoc⟩
    · refine hfuture.trans (iSup_le fun U₂ ↦ ?_)
      refine le_trans ?_ (le_sSup (Set.mem_range_self U₂))
      refine le_inf (le_iInf₂ fun y hyV ↦ ?_) inf_le_right
      have hy_gt : y₀ < y := lt_of_not_ge fun hle ↦ hyV ((hmin y hle).symm ▸ hy₀)
      exact inf_le_left.trans (iInf₂_le y hy_gt)
    · let a₀ : Ω := Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩
      have hy₀_notPast : y₀ ∉ Set.Icc a₀ γ₀ := fun h ↦ not_le_of_gt hγ₀y₀ h.2
      have hpast := bvSep_Icc_of_t2 hsingle htot hinj hcont hy₀_notPast
      have hboth : (⊤ : B) ≤
          (⨆ (U₁ : {U : Set X // IsOpen U}),
            (⨅ y ∈ Set.Icc a₀ γ₀, (sSup ((e y) '' U₁.val))ᶜ) ⊓ sSup ((e y₀) '' U₁.val)) ⊓
          (⨆ (U₂ : {U : Set X // IsOpen U}),
            (⨅ (y : Ω) (_ : y₀ < y), (sSup ((e y) '' U₂.val))ᶜ) ⊓ sSup ((e y₀) '' U₂.val)) :=
        le_inf hpast hfuture
      refine hboth.trans ?_
      rw [iSup_inf_eq]
      refine iSup_le fun U₁ ↦ ?_
      rw [inf_iSup_eq]
      refine iSup_le fun U₂ ↦ ?_
      let U : {U : Set X // IsOpen U} := ⟨U₁.val ∩ U₂.val, U₁.property.inter U₂.property⟩
      refine le_trans ?_ (le_sSup (Set.mem_range_self U))
      refine le_inf (le_iInf₂ fun y hyV ↦ ?_) ?_
      · rcases le_or_gt y γ₀ with hyγ₀ | hγ₀y
        · have hyIcc : y ∈ Set.Icc a₀ γ₀ := by
            refine ⟨?_, hyγ₀⟩
            rw [← Ordinal.ToType.mk.symm.le_iff_le]
            simp only [a₀, OrderIso.symm_apply_apply]
            exact Subtype.mk_le_mk.mpr zero_le
          refine inf_le_left.trans (inf_le_left.trans ((iInf₂_le y hyIcc).trans ?_))
          exact compl_le_compl (sSup_le_sSup (Set.image_mono Set.inter_subset_left))
        · have hy_gt : y₀ < y := lt_of_not_ge fun hle ↦ hyV (hIoc ⟨hγ₀y, hle⟩)
          refine inf_le_right.trans (inf_le_left.trans ((iInf₂_le y hy_gt).trans ?_))
          exact compl_le_compl (sSup_le_sSup (Set.image_mono Set.inter_subset_right))
      · rw [← inf_sSup_image_eq_sSup_inter (hsingle y₀)]
        exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
  · simp only [hy₀, ↓reduceIte]
    symm
    rw [sSup_range, iSup_eq_bot]
    intro U
    exact le_bot_iff.mp ((inf_le_inf_right _ (iInf₂_le y₀ hy₀)).trans_eq compl_inf_eq_bot)

end HausdorffEmbedding

section FodorUnboundedFiber

/-- **Fodor's Unbounded-Fiber Theorem on $\omega_1$**: every function
`f : (Ordinal.omega 1 : Ordinal.{u}).ToType → (Ordinal.omega 1 : Ordinal.{u}).ToType` that is
regressive on non-minimal elements (`(∃ β, β < α) → f α < α`) admits a value `α₀` whose fiber
`{α | f α = α₀}` is unbounded in `ω₁`. -/
theorem exists_unbounded_fiber_of_regressive_omegaOne
    (f : (Ordinal.omega 1 : Ordinal.{u}).ToType → (Ordinal.omega 1 : Ordinal.{u}).ToType)
    (hreg : ∀ α, (∃ β, β < α) → f α < α) :
    ∃ α₀ : (Ordinal.omega 1 : Ordinal.{u}).ToType,
      ∀ β : (Ordinal.omega 1 : Ordinal.{u}).ToType, ∃ α, β < α ∧ f α = α₀ := by
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  by_contra hnot
  push Not at hnot
  choose b hb using hnot
  have hup : ∀ δ : Ω, ∃ u : Ω, ∀ α₀ ≤ δ, b α₀ < u := fun δ ↦ by
    have hIic_cnt : (Set.Iic δ).Countable := by
      have hEq : Set.Iic δ = Set.Iio (Ordinal.omegaOneSucc δ) := by
        ext x
        simp only [Set.mem_Iic, Set.mem_Iio, ← not_lt (a := δ), ← not_le (b := x)]
        exact not_congr Ordinal.omegaOneSucc_le_iff.symm
      rw [hEq]
      exact Ordinal.countable_Iio_omegaOneToType (Ordinal.omegaOneSucc δ)
    obtain ⟨u, hu⟩ := Ordinal.exists_gt_of_countable_omegaOneToType (hIic_cnt.image b)
    exact ⟨u, fun α₀ hle ↦ hu (b α₀) ⟨α₀, hle, rfl⟩⟩
  choose u hu using hup
  let γ₀ : Ω := Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩
  let γ : ℕ → Ω := Nat.rec γ₀ fun _ prev ↦ max (Ordinal.omegaOneSucc prev) (u prev)
  have hγ_succ : ∀ n : ℕ, γ n < γ (n + 1) := fun n ↦
    (Ordinal.lt_omegaOneSucc (γ n)).trans_le (le_max_left _ _)
  have hγ_u : ∀ n : ℕ, u (γ n) ≤ γ (n + 1) := fun n ↦ le_max_right _ _
  obtain ⟨δ_top, hδ_top⟩ :=
    Ordinal.exists_gt_of_countable_omegaOneToType (Set.countable_range γ)
  let UBs : Set Ω := {δ : Ω | ∀ n : ℕ, γ n ≤ δ}
  have hUBs_ne : UBs.Nonempty := ⟨δ_top, fun n ↦ (hδ_top (γ n) ⟨n, rfl⟩).le⟩
  let δStar : Ω := wellFounded_lt.min UBs hUBs_ne
  have hδStar_ub : ∀ n : ℕ, γ n ≤ δStar := wellFounded_lt.min_mem UBs hUBs_ne
  have hδStar_lt : ∀ n : ℕ, γ n < δStar := fun n ↦ (hγ_succ n).trans_le (hδStar_ub (n + 1))
  have hf_lt : f δStar < δStar := hreg δStar ⟨γ 0, hδStar_lt 0⟩
  have hf_not_ub : ¬ ∀ n : ℕ, γ n ≤ f δStar := fun hub ↦
    wellFounded_lt.not_lt_min UBs hub hf_lt
  push Not at hf_not_ub
  obtain ⟨n, hn⟩ := hf_not_ub
  have hb_lt : b (f δStar) < δStar :=
    (hu (γ n) (f δStar) hn.le).trans_le ((hγ_u n).trans (hδStar_lt (n + 1)).le)
  exact hb (f δStar) δStar hb_lt rfl

end FodorUnboundedFiber

section ForcedContinuousInjDefs

/-- Boolean-valued ground-base continuous injection `e : Y → X → B` between ground topological
spaces `Y` and `X`: single-valuedness, totality, injectivity, and ground-base continuity (the first
four clauses of `Forcing.IsForcedGroundEmbedding`). -/
def IsForcedGroundContinuousInj (B : Type*) [CompleteBooleanAlgebra B]
    (Y X : Type*) [TopologicalSpace Y] [TopologicalSpace X] (e : Y → X → B) : Prop :=
  (∀ (y : Y) ⦃x₁ x₂ : X⦄, x₁ ≠ x₂ → e y x₁ ⊓ e y x₂ = ⊥) ∧
  (∀ y : Y, sSup (Set.range (e y)) = ⊤) ∧
  (∀ ⦃y₁ y₂ : Y⦄ (x : X), y₁ ≠ y₂ → e y₁ x ⊓ e y₂ x = ⊥) ∧
  (∀ U : Set X, IsOpen U → ∀ y : Y,
    sSup ((e y) '' U) ≤
      sSup ((fun V : {V : Set Y // IsOpen V} ↦
        sInf ((fun y' : Y ↦ sSup ((e y') '' U)) '' V.val)) '' {V | y ∈ V.val}))

lemma isForcedGroundContinuousInj_def (B : Type*) [CompleteBooleanAlgebra B]
    (Y X : Type*) [TopologicalSpace Y] [TopologicalSpace X] (e : Y → X → B) :
    IsForcedGroundContinuousInj B Y X e =
      ((∀ (y : Y) ⦃x₁ x₂ : X⦄, x₁ ≠ x₂ → e y x₁ ⊓ e y x₂ = ⊥) ∧
      (∀ y : Y, sSup (Set.range (e y)) = ⊤) ∧
      (∀ ⦃y₁ y₂ : Y⦄ (x : X), y₁ ≠ y₂ → e y₁ x ⊓ e y₂ x = ⊥) ∧
      (∀ U : Set X, IsOpen U → ∀ y : Y,
        sSup ((e y) '' U) ≤
          sSup ((fun V : {V : Set Y // IsOpen V} ↦
            sInf ((fun y' : Y ↦ sSup ((e y') '' U)) '' V.val)) '' {V | y ∈ V.val}))) := by
  rfl

@[grind =]
lemma isForcedGroundContinuousInj_iff {B : Type*} [CompleteBooleanAlgebra B]
    {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] {e : Y → X → B} :
    IsForcedGroundContinuousInj B Y X e ↔
      (∀ (y : Y) ⦃x₁ x₂ : X⦄, x₁ ≠ x₂ → e y x₁ ⊓ e y x₂ = ⊥) ∧
      (∀ y : Y, sSup (Set.range (e y)) = ⊤) ∧
      (∀ ⦃y₁ y₂ : Y⦄ (x : X), y₁ ≠ y₂ → e y₁ x ⊓ e y₂ x = ⊥) ∧
      (∀ U : Set X, IsOpen U → ∀ y : Y,
        sSup ((e y) '' U) ≤
          sSup ((fun V : {V : Set Y // IsOpen V} ↦
            sInf ((fun y' : Y ↦ sSup ((e y') '' U)) '' V.val)) '' {V | y ∈ V.val})) := by
  rfl

/-- Boolean-valued cover-escaping property for `e : ω₁ → X → B` with respect to a `B`-valued family
`u : Set X → B`: every `U : Set X` weighted by `u U` is forced to contain `e α` only for a bounded
initial segment of `α < ω₁`. -/
def IsForcedCoverEscaping {B : Type*} [CompleteBooleanAlgebra B] {X : Type*}
    (u : Set X → B) (e : (Ordinal.omega 1 : Ordinal.{u}).ToType → X → B) : Prop :=
  ∀ U : Set X,
    u U ≤
      ⨆ β : (Ordinal.omega 1 : Ordinal.{u}).ToType,
        ⨅ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (_ : β < α),
          (sSup ((e α) '' U))ᶜ

lemma isForcedCoverEscaping_def {B : Type*} [CompleteBooleanAlgebra B] {X : Type*}
    (u : Set X → B) (e : (Ordinal.omega 1 : Ordinal.{u}).ToType → X → B) :
    IsForcedCoverEscaping u e =
      (∀ U : Set X,
        u U ≤
          ⨆ β : (Ordinal.omega 1 : Ordinal.{u}).ToType,
            ⨅ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (_ : β < α),
              (sSup ((e α) '' U))ᶜ) := by
  rfl

@[grind =]
lemma isForcedCoverEscaping_iff {B : Type*} [CompleteBooleanAlgebra B] {X : Type*}
    {u : Set X → B} {e : (Ordinal.omega 1 : Ordinal.{u}).ToType → X → B} :
    IsForcedCoverEscaping u e ↔
      ∀ U : Set X,
        u U ≤
          ⨆ β : (Ordinal.omega 1 : Ordinal.{u}).ToType,
            ⨅ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (_ : β < α),
              (sSup ((e α) '' U))ᶜ := by
  rfl

/-- **Sharpness Obstruction on `PUnit`**: no nontrivial complete Boolean algebra `B` admits a
forced ground-base continuous injection of $\omega_1$ into the one-point space `PUnit.{u + 1}`. -/
theorem not_exists_isForcedGroundContinuousInj_omegaOne_punit
    (B : Type*) [CompleteBooleanAlgebra B] [Nontrivial B] :
    ¬ ∃ e : (Ordinal.omega 1 : Ordinal.{u}).ToType → PUnit.{u + 1} → B,
        IsForcedGroundContinuousInj B (Ordinal.omega 1 : Ordinal.{u}).ToType PUnit.{u + 1} e := by
  rintro ⟨e, -, htot, hinj, -⟩
  let a₀ : (Ordinal.omega 1 : Ordinal.{u}).ToType := Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩
  let a₁ := Ordinal.omegaOneSucc a₀
  have hne : a₀ ≠ a₁ := ne_of_lt (Ordinal.lt_omegaOneSucc a₀)
  have htop : ∀ y, e y PUnit.unit = ⊤ := fun y ↦ by
    have h := htot y
    rw [sSup_range] at h
    simpa [iSup_unique] using h
  have hbot : (⊤ : B) = ⊥ := by
    have := hinj PUnit.unit hne
    rwa [htop a₀, htop a₁, inf_idem] at this
  exact top_ne_bot hbot

end ForcedContinuousInjDefs

end PaperLib.Topology.Cardinal
