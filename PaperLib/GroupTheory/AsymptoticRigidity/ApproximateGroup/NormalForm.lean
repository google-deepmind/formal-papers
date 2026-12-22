module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.ProgressiveCover
public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.StepBound

/-!
# Final Assembly of the Breuillard–Green–Tao Coset Nilprogression Theorem

This module assembles the sharp nilpotency step bound (`StepBound.lean`), the progressive basis
with box injectivity and small-ball covering (`ProgressiveCover.lean`), and the Lie-model covering
of `A_n` into the complete proof under standard Lean axioms of
`Group.breuillardGreenTao_cosetNilprogression.{u}`.

## Main declarations

* `Group.IsCosetNilprogressionInNormalForm.mono_const`: monotonicity of coset nilprogression
  normal form in the constant `C`.
* `Group.gleasonBallSubgroup_le_normalizer_zero` & `Group.quotGleasonToNormalizerQuotient`:
  embedding of the Gleason ball quotient `Q_n` into `N_{G_n}(H_n) / H_n`.
* `Group.LieSandwich.exists_cover_A_gleasonBall`: uniform finite covering of `seq.A n` by
  translates of an arbitrarily small Gleason ball `gleasonBall (S.B n) r`.
* `Group.ApproxSeq.exists_cosetNilprogression_eventually`: every approximate-subgroup sequence
  admits uniform coset nilprogressions in normal form with sharp step bound a.e.
* `Group.breuillardGreenTaoCosetNilprogression_type_zero` &
  `Group.breuillardGreenTao_cosetNilprogression_proof`: the full universe-polymorphic
  Breuillard–Green–Tao structure theorem under standard Lean axioms.
-/

@[expose] public section

open Filter Topology Set
open scoped Pointwise commutatorElement

namespace Group

section NormalFormAssembly

/-- Monotonicity of `Group.IsCosetNilprogressionInNormalForm` in the normal-form constant `C`. -/
theorem IsCosetNilprogressionInNormalForm.mono_const {G : Type*} [Group G]
    {P : Set G} {r s : ℕ} {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂)
    (hP : IsCosetNilprogressionInNormalForm P r s C₁) :
    IsCosetNilprogressionInNormalForm P r s C₂ := by
  rcases hP with ⟨D, ⟨hHfin, hC₁, hstep, hut, hinj, hvol⟩, rfl⟩
  have hscale_pos : ∀ i : Fin r, 0 < D.quotientProgression.scale i := fun i ↦
    lt_of_lt_of_le zero_lt_one (hstep.1 i)
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁
  refine ⟨D, ⟨hHfin, hC₁.trans hC, hstep,
    D.quotientProgression.isUpperTriangular_mono hC hscale_pos hut,
    hinj.mono (orderedBox_anti hC₁_pos hC fun i ↦ le_of_lt (hscale_pos i)),
    hvol.trans (mul_le_mul_of_nonneg_right hC (Finset.prod_nonneg fun i _ ↦ ?_))⟩, rfl⟩
  have h1 : (1 : ℤ) ≤ ⌊D.quotientProgression.scale i⌋ :=
    Int.le_floor.mpr (by simpa using hstep.1 i)
  have h1r : (1 : ℝ) ≤ (⌊D.quotientProgression.scale i⌋ : ℝ) := by exact_mod_cast h1
  linarith

/-- Pushing a normal-form `Nilprogression` forward along an injective group homomorphism preserves
step, rank, and normal-form constant. -/
theorem Nilprogression.isInNormalForm_map {Q₀ Q : Type*} [Group Q₀] [Group Q]
    {f : Q₀ →* Q} (hf : Function.Injective f) {r s : ℕ} {C : ℝ}
    {P₀ : Nilprogression Q₀ r} (hP₀ : P₀.IsInNormalForm s C) :
    (Nilprogression.mk (f ∘ P₀.gen) P₀.scale).IsInNormalForm s C := by
  rcases hP₀ with ⟨hC, ⟨hscale, hnil⟩, hut, hinj, hvol⟩
  refine ⟨hC, ⟨hscale, ?_⟩, ?_, ?_, ?_⟩
  · have hsub :
        (Nilprogression.mk (f ∘ P₀.gen) P₀.scale).subgroup = P₀.subgroup.map f := by
      rw [Nilprogression.subgroup_mk, Nilprogression.subgroup_def, MonoidHom.map_closure,
        Set.range_comp]
    rw [hsub]
    exact (isNilpotentOfStep_congr (Subgroup.equivMapOfInjective P₀.subgroup f hf)).mp hnil
  · intro i j hij b₁ b₂
    have hmem := hut i j hij b₁ b₂
    have hcomm : ⁅signedGen (f (P₀.gen i)) b₁, signedGen (f (P₀.gen j)) b₂⁆ =
        f ⁅signedGen (P₀.gen i) b₁, signedGen (P₀.gen j) b₂⁆ := by
      rw [map_commutatorElement, map_signedGen, map_signedGen]
    change ⁅signedGen (f (P₀.gen i)) b₁, signedGen (f (P₀.gen j)) b₂⁆ ∈ _
    rw [hcomm]
    have htail : tailGen (f ∘ P₀.gen) j = f ∘ tailGen P₀.gen j := rfl
    rw [htail, ← image_noncommProgression f]
    exact Set.mem_image_of_mem f hmem
  · intro n₁ hn₁ n₂ hn₂ hEq
    have hev : ∀ n, evalOrderedBox (f ∘ P₀.gen) n = f (evalOrderedBox P₀.gen n) := fun n ↦
      (map_evalOrderedBox f P₀.gen n).symm
    rw [hev, hev] at hEq
    exact hinj hn₁ hn₂ (hf hEq)
  · have himg :
        (Nilprogression.mk (f ∘ P₀.gen) P₀.scale).progression = f '' P₀.progression := by
      rw [Nilprogression.progression_mk, Nilprogression.progression_def]
      exact (image_noncommProgression f P₀.gen P₀.scale).symm
    rw [himg, Set.ncard_image_of_injective _ hf]
    exact hvol

/-- Under the Gleason escape and conjugation bounds with `ρ ≤ δ`, `gleasonBallSubgroup B ρ`
lies inside the normalizer of `gleasonZeroSubgroup B hBinv`. -/
theorem gleasonBallSubgroup_le_normalizer_zero {G : Type*} [Group G] {B : Set G}
    {hBinv : B⁻¹ = B} {δ C ρ : ℝ} (hρδ : ρ ≤ δ)
    (hδ : ∀ L : List G, (L.map (escapeNorm B)).sum < δ → L.prod ∈ B)
    (hconj : ∀ k ∈ B, ∀ g : G, gleasonNorm B (k * g * k⁻¹) ≤ C * gleasonNorm B g) :
    gleasonBallSubgroup B ρ ≤ Subgroup.normalizer (gleasonZeroSubgroup B hBinv : Set G) := by
  have hconjB : ∀ k ∈ B, ∀ h ∈ gleasonZeroSubgroup B hBinv,
      k * h * k⁻¹ ∈ gleasonZeroSubgroup B hBinv := fun k hk h hh ↦
    le_antisymm ((hconj k hk h).trans (by rw [mem_gleasonZeroSubgroup_iff.mp hh, mul_zero]))
      (gleasonNorm_nonneg B _)
  refine (Subgroup.closure_le _).mpr fun k hk ↦ ?_
  rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
  intro h
  have hkB : k ∈ B := mem_of_gleasonNorm_lt hδ (lt_of_lt_of_le hk hρδ)
  have hkinvB : k⁻¹ ∈ B := by rw [← hBinv]; exact Set.inv_mem_inv.mpr hkB
  constructor
  · intro hh; exact hconjB k hkB h hh
  · intro hh; simpa [mul_assoc] using hconjB k⁻¹ hkinvB (k * h * k⁻¹) hh

/-- Canonical homomorphism from the Gleason ball quotient `Q = gleasonBallSubgroup B ρ ⧸ core`
into `(gleasonZeroSubgroup B hBinv).normalizerQuotient`. -/
noncomputable def quotGleasonToNormalizerQuotient {G : Type*} [Group G] {B : Set G}
    (hBinv : B⁻¹ = B) (ρ : ℝ) [(gleasonCoreIn B hBinv ρ).Normal]
    (hle : gleasonBallSubgroup B ρ ≤ Subgroup.normalizer (gleasonZeroSubgroup B hBinv : Set G)) :
    (gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ) →*
      (gleasonZeroSubgroup B hBinv).normalizerQuotient :=
  QuotientGroup.lift (gleasonCoreIn B hBinv ρ)
    ((gleasonZeroSubgroup B hBinv).normalizerQuotientMk.comp (Subgroup.inclusion hle))
    (fun g hg ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.normalizerQuotientMk_eq_one_iff]
      exact Subgroup.mem_subgroupOf.mp hg)

/-- `quotGleasonToNormalizerQuotient` is injective. -/
theorem quotGleasonToNormalizerQuotient_injective {G : Type*} [Group G] {B : Set G}
    (hBinv : B⁻¹ = B) (ρ : ℝ) [(gleasonCoreIn B hBinv ρ).Normal]
    (hle : gleasonBallSubgroup B ρ ≤ Subgroup.normalizer (gleasonZeroSubgroup B hBinv : Set G)) :
    Function.Injective (quotGleasonToNormalizerQuotient hBinv ρ hle) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  change (gleasonZeroSubgroup B hBinv).normalizerQuotientMk (Subgroup.inclusion hle g) = 1 at hq
  rw [Subgroup.normalizerQuotientMk_eq_one_iff] at hq
  exact (QuotientGroup.eq_one_iff g).mpr (Subgroup.mem_subgroupOf.mpr hq)

/-- Uniform finite-translate covering of `seq.A n` by an arbitrarily small open Gleason ball
`gleasonBall (S.B n) r` (`r > 0`). -/
theorem LieSandwich.exists_cover_A_gleasonBall {seq : ApproxSeq} {M : LieQuotient seq}
    (S : LieSandwich M) {r : ℝ} (hr : 0 < r) :
    ∃ M_A : ℕ, 1 ≤ M_A ∧
      ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∃ F_A : Finset (seq.G n), F_A.card ≤ M_A ∧
          seq.A n ⊆ (F_A : Set (seq.G n)) * gleasonBall (S.B n) r := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
  have hk' : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < r := by simpa [Nat.cast_add, Nat.cast_one] using hk
  let W_L : Set M.L := ⋂ j : Fin (k + 1), (fun x : M.L ↦ x ^ j.val) ⁻¹' S.Uin
  have hW_nhds : W_L ∈ 𝓝 (1 : M.L) :=
    Filter.iInter_mem.mpr fun j ↦
      (continuous_pow j.val).continuousAt.preimage_mem_nhds (by simpa using S.Uin_mem_nhds)
  let V_mod : Set seq.Model := (Subtype.val : M.G₀ → seq.Model) '' (M.q ⁻¹' interior W_L)
  have hV_nhds : V_mod ∈ 𝓝 (1 : seq.Model) :=
    (M.isOpen_coe_preimage_q isOpen_interior).mem_nhds
      ⟨1, by simpa using mem_interior_iff_mem_nhds.mpr hW_nhds, rfl⟩
  obtain ⟨FX, -, hFXcov⟩ := seq.exists_finset_cover_ultraSet_A hV_nhds
  let rep : seq.boundedSubgroup → ∀ n, seq.G n :=
    fun x ↦ Classical.choose (UltraGroup.mk_surjective x.val)
  have hrep : ∀ x, UltraGroup.mk (rep x) = x.val :=
    fun x ↦ Classical.choose_spec (UltraGroup.mk_surjective x.val)
  let E : ∀ n, Set (seq.G n) :=
    fun n ↦ {g : seq.G n | ∀ j : ℕ, j < k + 1 → g ^ j ∈ S.B n}
  have hE_ball : ∀ n, E n ⊆ gleasonBall (S.B n) r := fun n g hg ↦
    lt_of_le_of_lt
      ((gleasonNorm_le_escapeNorm (S.B n) g).trans
        (escapeNorm_le_inv_of_forall_lt (Nat.succ_pos k) hg))
      hk'
  have hmk_pow : ∀ (z : ∀ n, seq.G n) (m : ℕ),
      (UltraGroup.mk z) ^ m = UltraGroup.mk (fun n ↦ z n ^ m) := fun z m ↦ by
    induction m with
    | zero => simp [UltraGroup.mk_one]
    | succ m ih => simp only [pow_succ, ih, UltraGroup.mk_mul]
  have hW_E : ∀ d : M.liftSubgroup, M.projL d ∈ W_L → d.val.val ∈ ultraSet E := by
    intro d hd
    obtain ⟨z, hz⟩ := UltraGroup.mk_surjective d.val.val
    have hpow_ae : ∀ j : Fin (k + 1),
        ∀ᶠ n in (ultraFilter : Filter ℕ), z n ^ j.val ∈ S.B n := by
      intro j
      have hU : M.projL (d ^ j.val) ∈ S.Uin := by
        rw [map_pow]
        exact Set.mem_iInter.mp hd j
      have hB : (d ^ j.val).val.val ∈ ultraSet S.B := S.mem_ultraSet_B_of_mem_Uin (d ^ j.val) hU
      have heq : (d ^ j.val).val.val = UltraGroup.mk (fun n ↦ z n ^ j.val) := by
        have h1 : (d ^ j.val).val.val = d.val.val ^ j.val := rfl
        rw [h1, ← hz, hmk_pow]
      rw [heq, mem_ultraSet_mk] at hB
      exact hB
    rw [← hz, mem_ultraSet_mk]
    exact (Filter.eventually_all.mpr hpow_ae).mono fun n hn j hj ↦ hn ⟨j, hj⟩
  have hAcov_u : ultraSet seq.A ⊆ ultraSet (fun n ↦ ⋃ x ∈ FX, rep x n • E n) := by
    rw [ultraSet_iUnion_finset]
    intro a ha
    have ha_bd : a ∈ seq.boundedSubgroup :=
      seq.mem_boundedSubgroup_iff.mpr ⟨1, by simpa using ha⟩
    rcases Set.mem_iUnion₂.mp (hFXcov ⟨⟨a, ha_bd⟩, ha, rfl⟩) with
      ⟨x, hxFX, v, hv, hEq⟩
    rcases hv with ⟨y, hy, rfl⟩
    have hdiff_proj : seq.proj (x⁻¹ * ⟨a, ha_bd⟩) = (y : seq.Model) := by
      rw [map_mul, map_inv]
      have hEq' : seq.proj x * (y : seq.Model) = seq.proj ⟨a, ha_bd⟩ := hEq
      rw [← hEq', inv_mul_cancel_left]
    have hdiff_G₀ : seq.proj (x⁻¹ * ⟨a, ha_bd⟩) ∈ M.G₀ := hdiff_proj ▸ y.property
    have hdiff_E : (x⁻¹ * ⟨a, ha_bd⟩).val ∈ ultraSet E := by
      refine hW_E ⟨x⁻¹ * ⟨a, ha_bd⟩, hdiff_G₀⟩ ?_
      rw [M.projL_apply]
      have hyEq : (⟨seq.proj (x⁻¹ * ⟨a, ha_bd⟩), hdiff_G₀⟩ : M.G₀) = y :=
        Subtype.ext hdiff_proj
      rw [hyEq]
      exact interior_subset hy
    refine Set.mem_iUnion₂.mpr ⟨x, hxFX, ?_⟩
    rw [ultraSet_smul, hrep x]
    refine ⟨(x⁻¹ * ⟨a, ha_bd⟩).val, hdiff_E, ?_⟩
    change x.val * (x.val⁻¹ * a) = a
    group
  have hAcov_ae : ∀ᶠ n in (ultraFilter : Filter ℕ),
      seq.A n ⊆ ⋃ x ∈ FX, rep x n • E n :=
    ultraSet_subset_iff.mp hAcov_u
  refine ⟨FX.card + 1, Nat.succ_le_succ (Nat.zero_le _), hAcov_ae.mono fun n hcov ↦ ?_⟩
  let F_A : Finset (seq.G n) := FX.image (fun x ↦ rep x n)
  refine ⟨F_A, (Finset.card_image_le).trans (Nat.le_succ _), fun a ha ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (hcov ha) with ⟨x, hxFX, e, he, rfl⟩
  exact ⟨rep x n, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxFX), e, hE_ball n he, rfl⟩

/-- **Sequence-Level Breuillard–Green–Tao Theorem**: for every approximate-subgroup sequence
`seq`, there exist uniform constants `Ccov ≥ 1`, `Cnf ≥ 1`, rank `r`, and step `s` with
`(s : ℤ) ≤ 6 * ⌊Real.logb 2 seq.K⌋ + 6` such that a.e. along `ultraFilter`, `seq.A n` is
covered by at most `Ccov` left translates `X ⊆ seq.A n ^ 4` of a rank-`r`, step-`s`,
`Cnf`-normal-form coset nilprogression `P ⊆ seq.A n ^ 4`. -/
theorem ApproxSeq.exists_cosetNilprogression_eventually (seq : ApproxSeq) :
    ∃ (Ccov Cnf : ℝ) (r s : ℕ), 1 ≤ Ccov ∧ 1 ≤ Cnf ∧
      (s : ℤ) ≤ 6 * ⌊Real.logb 2 seq.K⌋ + 6 ∧
      ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∃ (X P : Set (seq.G n)),
          X.Finite ∧ X ⊆ seq.A n ^ 4 ∧
          IsCosetNilprogressionInNormalForm P r s Cnf ∧
          P ⊆ seq.A n ^ 4 ∧ (X.ncard : ℝ) ≤ Ccov ∧ seq.A n ⊆ X * P := by
  classical
  obtain ⟨M, S, F, ρ, s, hρ_pos, hρ_le, hs_bd, hB_sub, hnilQ⟩ :=
    seq.exists_sharp_nilpotent_ballQuotient
  obtain ⟨r, u, C_raw, η₀, hC_raw, hη₀_pos, hu_pos, hu_lim, hraw, hinj, hcov⟩ :=
    F.exists_progressive_basis_cover hρ_pos hρ_le hnilQ
  let η : ℝ := min η₀ (min (2 / (C_raw + 1)) (F.δ / ((r : ℝ) + 1)))
  have hη_pos : 0 < η := lt_min hη₀_pos
    (lt_min (div_pos (by norm_num) (by linarith)) (div_pos F.δ_pos (by positivity)))
  have hη_le_η₀ : η ≤ η₀ := min_le_left _ _
  have hCη_le_2 : C_raw * η ≤ 2 := by
    have h1 : η ≤ 2 / (C_raw + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : C_raw * η ≤ C_raw * (2 / (C_raw + 1)) := mul_le_mul_of_nonneg_left h1 hC_raw
    have h3 : C_raw * (2 / (C_raw + 1)) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < C_raw + 1)]
      linarith
    exact h2.trans h3
  have hrη_lt_δ : (r : ℝ) * η < F.δ := by
    have h1 : η ≤ F.δ / ((r : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (r : ℝ) * η ≤ (r : ℝ) * (F.δ / ((r : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg r)
    have h3 : (r : ℝ) * (F.δ / ((r : ℝ) + 1)) < F.δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) + 1)]
      nlinarith [F.δ_pos]
    exact lt_of_le_of_lt h2 h3
  obtain ⟨η_cov, N_cov, hη_cov_pos, hN_cov, hFcov_ae⟩ := hcov (η / 2) (by linarith)
  let η_cov' : ℝ := min η_cov ρ
  have hη_cov'_pos : 0 < η_cov' := lt_min hη_cov_pos hρ_pos
  obtain ⟨M_A, hM_A, hFA_ae⟩ := S.exists_cover_A_gleasonBall hη_cov'_pos
  have hu_pos_all : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ i : Fin r, 0 < gleasonNorm (S.B n) (u i n) :=
    Filter.eventually_all.mpr hu_pos
  have hu_small_all : ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ i : Fin r, gleasonNorm (S.B n) (u i n) < min ρ η :=
    Filter.eventually_all.mpr fun i ↦
      ((Metric.tendsto_nhds.mp (hu_lim i)) (min ρ η)
        (lt_min hρ_pos hη_pos)).mono fun n hn ↦ by
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
  let Ccov : ℝ := (M_A : ℝ) * (N_cov : ℝ)
  let Cnf : ℝ := hallVolumeConst r 2
  have hCcov_ge : 1 ≤ Ccov := by
    have h1 : (1 : ℝ) ≤ (M_A : ℝ) := by exact_mod_cast hM_A
    have h2 : (1 : ℝ) ≤ (N_cov : ℝ) := by exact_mod_cast hN_cov
    nlinarith
  have hCnf_ge : 1 ≤ Cnf := one_le_hallVolumeConst r (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨Ccov, Cnf, r, s, hCcov_ge, hCnf_ge, hs_bd, ?_⟩
  have hev := S.B_props.and (hB_sub.and (F.escape_sum.and (F.conj_le.and
    (hnilQ.and (hu_pos_all.and (hu_small_all.and (hraw.and (hinj.and
      (hFcov_ae.and hFA_ae)))))))))
  refine hev.mono fun n ⟨⟨hBfin, _, hBinv⟩, hBsubn, hδn, hconjn, hniln, huposn, husmalln,
      hrawn, hinjn, hFcovn, hFAn⟩ ↦ ?_
  have hle : gleasonBallSubgroup (S.B n) ρ ≤
      Subgroup.normalizer (gleasonZeroSubgroup (S.B n) hBinv : Set (seq.G n)) :=
    gleasonBallSubgroup_le_normalizer_zero hρ_le hδn hconjn
  have hnorm : (gleasonCoreIn (S.B n) hBinv ρ).Normal :=
    normal_gleasonCoreIn hρ_le hδn hconjn
  let _ : (gleasonCoreIn (S.B n) hBinv ρ).Normal := hnorm
  have hu_mem : ∀ i : Fin r, u i n ∈ gleasonBallSubgroup (S.B n) ρ := fun i ↦
    Subgroup.subset_closure (lt_of_lt_of_le (husmalln i) (min_le_left _ _))
  have hu_le_η : ∀ i : Fin r, gleasonNorm (S.B n) (u i n) ≤ η := fun i ↦
    le_of_lt (lt_of_lt_of_le (husmalln i) (min_le_right _ _))
  let H : Subgroup (seq.G n) := gleasonZeroSubgroup (S.B n) hBinv
  let D : CosetNilprogression (seq.G n) r :=
    { finitePart := H
      normalizerGen := fun i ↦ ⟨u i n, hle (hu_mem i)⟩
      scale := fun i ↦ η / gleasonNorm (S.B n) (u i n) }
  let Q := gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ
  let uq : Fin r → Q := fun i ↦ QuotientGroup.mk ⟨u i n, hu_mem i⟩
  let P₀ : Nilprogression Q r := ⟨uq, D.scale⟩
  have hscale_ge1 : ∀ i : Fin r, 1 ≤ P₀.scale i := fun i ↦
    (one_le_div (huposn i)).mpr (hu_le_η i)
  have hscale_pos : ∀ i : Fin r, 0 < P₀.scale i := fun i ↦
    lt_of_lt_of_le zero_lt_one (hscale_ge1 i)
  have hstep : P₀.IsStepNilprogression s := ⟨hscale_ge1, (hniln hBinv).subgroup P₀.subgroup⟩
  have hut_raw : P₀.IsUpperTriangular (C_raw * η) :=
    Nilprogression.isUpperTriangular_of_raw uq (fun i ↦ gleasonNorm (S.B n) (u i n))
      huposn hη_pos (hrawn hBinv hu_mem)
  have hut : P₀.IsUpperTriangular 2 := P₀.isUpperTriangular_mono hCη_le_2 hscale_pos hut_raw
  have hinj_P₀ : Set.InjOn (evalOrderedBox P₀.gen) (orderedBox r P₀.scale 2) :=
    hinjn hBinv hu_mem η hη_pos hη_le_η₀
  have hP₀_nf : P₀.IsInNormalForm s Cnf :=
    P₀.isInNormalForm_of_upperTriangular_injOn (by norm_num : (1 : ℝ) ≤ 2) hstep hut hinj_P₀
  let φ : Q →* H.normalizerQuotient := quotGleasonToNormalizerQuotient hBinv ρ hle
  have hφ : Function.Injective φ := quotGleasonToNormalizerQuotient_injective hBinv ρ hle
  have hDq_eq : D.quotientProgression = Nilprogression.mk (φ ∘ P₀.gen) P₀.scale := by
    ext i <;> rfl
  have hD_nf : D.IsInNormalForm s Cnf := by
    refine ⟨hBfin.subset (gleasonZeroSubgroup_subset (hBinv := hBinv) F.δ_pos hδn), ?_⟩
    rw [hDq_eq]
    exact Nilprogression.isInNormalForm_map hφ hP₀_nf
  have hD_sub : D.carrier ⊆ seq.A n ^ 4 := by
    rintro _ ⟨h, hh, p, hp, rfl⟩
    refine hBsubn (mem_of_gleasonNorm_lt hδn ?_)
    have hh0 : gleasonNorm (S.B n) h = 0 := hh
    have hp_le : gleasonNorm (S.B n) p ≤ (r : ℝ) * η := by
      calc gleasonNorm (S.B n) p
          ≤ ∑ i : Fin r, (η / gleasonNorm (S.B n) (u i n)) * gleasonNorm (S.B n) (u i n) :=
            gleasonNorm_le_of_mem_noncommProgression hBinv hp
        _ = ∑ _i : Fin r, η := Finset.sum_congr rfl fun i _ ↦
            div_mul_cancel₀ η (ne_of_gt (huposn i))
        _ = (r : ℝ) * η := by simp
    calc gleasonNorm (S.B n) (h * p)
        ≤ gleasonNorm (S.B n) h + gleasonNorm (S.B n) p := gleasonNorm_mul_le (S.B n) h p
      _ ≤ 0 + (r : ℝ) * η := by linarith
      _ < F.δ := by linarith
  -- Construct covering translates X ⊆ seq.A n ⊆ seq.A n ^ 4 with |X| ≤ Ccov
  obtain ⟨F_cov, hFcov_card, hFcov_ball⟩ := hFcovn hBinv hu_mem
  obtain ⟨F_A, hFA_card, hFA_cov⟩ := hFAn
  let repQ : Q → gleasonBallSubgroup (S.B n) ρ :=
    fun q ↦ Classical.choose (QuotientGroup.mk_surjective q)
  have hrepQ : ∀ q : Q, QuotientGroup.mk (repQ q) = q :=
    fun q ↦ Classical.choose_spec (QuotientGroup.mk_surjective q)
  let Z : Finset (seq.G n) := (F_A ×ˢ F_cov).image (fun p ↦ p.1 * (repQ p.2).val)
  have hZ_card : Z.card ≤ M_A * N_cov := by
    calc Z.card ≤ (F_A ×ˢ F_cov).card := Finset.card_image_le
      _ = F_A.card * F_cov.card := Finset.card_product F_A F_cov
      _ ≤ M_A * N_cov := Nat.mul_le_mul hFA_card hFcov_card
  let P_half : Set (seq.G n) :=
    (H : Set (seq.G n)) *
      noncommProgression (fun i ↦ u i n) (fun i ↦ (η / 2) / gleasonNorm (S.B n) (u i n))
  have hA_Z_half : seq.A n ⊆ (Z : Set (seq.G n)) * P_half := by
    intro a ha
    rcases hFA_cov ha with ⟨x, hxF, g, hg_ball, rfl⟩
    have hg_ρ : gleasonNorm (S.B n) g < ρ := lt_of_lt_of_le hg_ball (min_le_right _ _)
    have hg_mem : g ∈ gleasonBallSubgroup (S.B n) ρ := Subgroup.subset_closure hg_ρ
    have hqg_lt : quotGleasonNorm (S.B n) hBinv ρ (QuotientGroup.mk ⟨g, hg_mem⟩) < η_cov := by
      rw [quotGleasonNorm_mk]
      exact lt_of_lt_of_le hg_ball (min_le_left _ _)
    rcases hFcov_ball (QuotientGroup.mk ⟨g, hg_mem⟩) hqg_lt with ⟨f, hfF, pq, hpq, hq_eq⟩
    change pq ∈ noncommProgression
      ((QuotientGroup.mk' (gleasonCoreIn (S.B n) hBinv ρ)) ∘
        (fun i ↦ (⟨u i n, hu_mem i⟩ : gleasonBallSubgroup (S.B n) ρ))) _ at hpq
    rw [← image_noncommProgression] at hpq
    rcases hpq with ⟨p_sub, hp_sub, rfl⟩
    have hp_amb : p_sub.val ∈ noncommProgression (fun i ↦ u i n)
        (fun i ↦ (η / 2) / gleasonNorm (S.B n) (u i n)) := by
      have hsub_comp : (fun i ↦ u i n) = (gleasonBallSubgroup (S.B n) ρ).subtype ∘
          (fun i ↦ (⟨u i n, hu_mem i⟩ : gleasonBallSubgroup (S.B n) ρ)) := rfl
      rw [hsub_comp, ← image_noncommProgression]
      exact Set.mem_image_of_mem _ hp_sub
    let h_sub : gleasonBallSubgroup (S.B n) ρ := (repQ f)⁻¹ * ⟨g, hg_mem⟩ * p_sub⁻¹
    have hh_mem : h_sub.val ∈ H := by
      have hq1 : (QuotientGroup.mk h_sub : Q) = 1 := by
        let π := QuotientGroup.mk' (gleasonCoreIn (S.B n) hBinv ρ)
        have hq_eq' : f * π p_sub = QuotientGroup.mk ⟨g, hg_mem⟩ := hq_eq
        change π ((repQ f)⁻¹ * ⟨g, hg_mem⟩ * p_sub⁻¹) = 1
        rw [map_mul, map_mul, map_inv, map_inv]
        change (QuotientGroup.mk (repQ f))⁻¹ *
          QuotientGroup.mk ⟨g, hg_mem⟩ * (π p_sub)⁻¹ = 1
        rw [hrepQ f, ← hq_eq']
        group
      have hh_core : h_sub ∈ gleasonCoreIn (S.B n) hBinv ρ :=
        (QuotientGroup.eq_one_iff h_sub).mp hq1
      exact Subgroup.mem_subgroupOf.mp hh_core
    refine ⟨x * (repQ f).val, Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(x, f), Finset.mem_product.mpr ⟨Finset.mem_coe.mp hxF, Finset.mem_coe.mp hfF⟩, rfl⟩),
      h_sub.val * p_sub.val, ⟨h_sub.val, hh_mem, p_sub.val, hp_amb, rfl⟩, ?_⟩
    change (x * (repQ f).val) * (((repQ f).val⁻¹ * g * p_sub.val⁻¹) * p_sub.val) = x * g
    group
  have hhalf_sq : ∀ x y : seq.G n,
      x ∈ P_half → y ∈ P_half → x⁻¹ * y ∈ D.carrier := by
    rintro _ _ ⟨h₁, hh₁, p₁, hp₁, rfl⟩ ⟨h₂, hh₂, p₂, hp₂, rfl⟩
    have hp₁_norm : p₁ ∈ Subgroup.normalizer (H : Set (seq.G n)) :=
      noncommProgression_subset_subgroup _ (fun i ↦ hle (hu_mem i)) hp₁
    have hp₁_inv_norm : p₁⁻¹ ∈ Subgroup.normalizer (H : Set (seq.G n)) :=
      (Subgroup.normalizer (H : Set (seq.G n))).inv_mem hp₁_norm
    have hconj_mem : p₁⁻¹ * (h₁⁻¹ * h₂) * p₁ ∈ H := by
      have h12 : h₁⁻¹ * h₂ ∈ H := H.mul_mem (H.inv_mem hh₁) hh₂
      simpa using (Subgroup.mem_normalizer_iff.mp hp₁_inv_norm (h₁⁻¹ * h₂)).mp h12
    have hp₁_inv : p₁⁻¹ ∈ noncommProgression (fun i ↦ u i n)
        (fun i ↦ (η / 2) / gleasonNorm (S.B n) (u i n)) := by
      rw [← inv_noncommProgression]
      exact Set.inv_mem_inv.mpr hp₁
    have hp_prod : p₁⁻¹ * p₂ ∈ noncommProgression D.ambientGen D.scale := by
      have hmul := mul_mem_noncommProgression_add hp₁_inv hp₂
      refine noncommProgression_mono_scale (fun i ↦ u i n) (fun i ↦ ?_) hmul
      rw [← add_div, add_halves]
    refine ⟨p₁⁻¹ * (h₁⁻¹ * h₂) * p₁, hconj_mem, p₁⁻¹ * p₂, hp_prod, ?_⟩
    group
  let Z' : Finset (seq.G n) := Z.filter (fun z ↦ ∃ a ∈ seq.A n, a ∈ z • P_half)
  let pick : seq.G n → seq.G n :=
    fun z ↦ if h : ∃ a ∈ seq.A n, a ∈ z • P_half then h.choose else 1
  let X_fin : Finset (seq.G n) := Z'.image pick
  refine ⟨(X_fin : Set (seq.G n)), D.carrier, X_fin.finite_toSet, ?_, ⟨D, hD_nf, rfl⟩,
    hD_sub, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨z, hz, rfl⟩
    have hex : ∃ a ∈ seq.A n, a ∈ z • P_half := (Finset.mem_filter.mp hz).2
    have hA_mem : pick z ∈ seq.A n := by
      dsimp only [pick]
      rw [dite_eq_left hex]
      exact hex.choose_spec.1
    exact Set.subset_pow (seq.hA n).one_mem (by decide : 4 ≠ 0) hA_mem
  · rw [Set.ncard_coe_finset]
    have hcard : X_fin.card ≤ M_A * N_cov :=
      (Finset.card_image_le).trans ((Finset.card_filter_le Z _).trans hZ_card)
    have hcast : (X_fin.card : ℝ) ≤ ((M_A * N_cov : ℕ) : ℝ) := by exact_mod_cast hcard
    simpa only [Ccov, Nat.cast_mul] using hcast
  · intro a ha
    rcases hA_Z_half ha with ⟨z, hzZ, u₂, hu₂, hza⟩
    have ha_smul : a ∈ z • P_half := ⟨u₂, hu₂, hza⟩
    have hz' : z ∈ Z' := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hzZ, a, ha, ha_smul⟩
    have hex : ∃ b ∈ seq.A n, b ∈ z • P_half := ⟨a, ha, ha_smul⟩
    have hpick_smul : pick z ∈ z • P_half := by
      dsimp only [pick]
      rw [dite_eq_left hex]
      exact hex.choose_spec.2
    rcases hpick_smul with ⟨u₁, hu₁, hzu₁⟩
    refine ⟨pick z, Finset.mem_coe.mpr (Finset.mem_image_of_mem pick hz'),
      u₁⁻¹ * u₂, hhalf_sq u₁ u₂ hu₁ hu₂, ?_⟩
    rw [← hzu₁, ← hza]
    dsimp only
    rw [smul_eq_mul]
    group

private structure ApproxCounterexample (K : ℝ) (n S_max : ℕ) : Type 1 where
  G : Type 0
  instGroup : Group G
  A : Set G
  hAfin : A.Finite
  hA : IsApproximateSubgroup K A
  hfail : ¬ ∃ (X P : Set G) (r s : ℕ),
    X.Finite ∧ X ⊆ A ^ 4 ∧ r ≤ n ∧ s ≤ S_max ∧
    IsCosetNilprogressionInNormalForm P r s ((n : ℝ) + 1) ∧
    P ⊆ A ^ 4 ∧ (X.ncard : ℝ) ≤ (n : ℝ) + 1 ∧ A ⊆ X * P

/-- The Breuillard–Green–Tao coset nilprogression property in `Type 0`, proved via ultrafilter
compactness from `ApproxSeq.exists_cosetNilprogression_eventually`. -/
theorem breuillardGreenTaoCosetNilprogression_type_zero :
    BreuillardGreenTaoCosetNilprogression.{0} := by
  rw [breuillardGreenTaoCosetNilprogression_iff]
  intro K hK
  by_contra hnot
  have hlog_nn : 0 ≤ Real.logb 2 K := Real.logb_nonneg one_lt_two hK
  have hS_nn : (0 : ℤ) ≤ 6 * ⌊Real.logb 2 K⌋ + 6 := by
    have hfl : (0 : ℤ) ≤ ⌊Real.logb 2 K⌋ := Int.floor_nonneg.mpr hlog_nn
    omega
  let S_max : ℕ := (6 * ⌊Real.logb 2 K⌋ + 6).toNat
  have hS_eq : (S_max : ℤ) = 6 * ⌊Real.logb 2 K⌋ + 6 := Int.toNat_of_nonneg hS_nn
  have hcex_ex : ∀ n : ℕ, Nonempty (ApproxCounterexample K n S_max) := fun n ↦ by
    have hnot_n : ¬ ∀ (G : Type 0) [Group G] (A : Set G),
        A.Finite → IsApproximateSubgroup K A →
        ∃ (X P : Set G) (r s : ℕ),
          X.Finite ∧ X ⊆ A ^ 4 ∧ r ≤ n ∧ s ≤ S_max ∧
          IsCosetNilprogressionInNormalForm P r s ((n : ℝ) + 1) ∧
          P ⊆ A ^ 4 ∧ (X.ncard : ℝ) ≤ (n : ℝ) + 1 ∧ A ⊆ X * P := fun hall ↦
      hnot ⟨(n : ℝ) + 1, (n : ℝ) + 1, n, S_max,
        by linarith [Nat.cast_nonneg (α := ℝ) n],
        by linarith [Nat.cast_nonneg (α := ℝ) n],
        hS_eq.le, hall⟩
    simp only [not_forall] at hnot_n
    rcases hnot_n with ⟨G, instG, A, hAfin, hA, hfail⟩
    exact ⟨⟨G, instG, A, hAfin, hA, hfail⟩⟩
  let cex : ∀ n : ℕ, ApproxCounterexample K n S_max := fun n ↦ Classical.choice (hcex_ex n)
  let _ : ∀ n : ℕ, Group (cex n).G := fun n ↦ (cex n).instGroup
  let seq : ApproxSeq :=
    ApproxSeq.ofApproxSubgroups hK (fun n ↦ (cex n).G) (fun n ↦ (cex n).A)
      (fun n ↦ (cex n).hAfin) (fun n ↦ (cex n).hA)
  obtain ⟨Ccov, Cnf, r, s, -, -, hs_bd, hev⟩ := seq.exists_cosetNilprogression_eventually
  have hs_le : s ≤ S_max := by
    have : (s : ℤ) ≤ (S_max : ℤ) := by rw [hS_eq]; exact hs_bd
    exact_mod_cast this
  obtain ⟨N_cov, hN_cov⟩ := exists_nat_ge Ccov
  obtain ⟨N_nf, hN_nf⟩ := exists_nat_ge Cnf
  let N₀ : ℕ := max r (max N_cov N_nf)
  have hge : ∀ᶠ n in (ultraFilter : Filter ℕ), N₀ ≤ n :=
    Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop N₀)
  have hfalse : ∀ᶠ n in (ultraFilter : Filter ℕ), False :=
    (hev.and hge).mono fun n ⟨⟨X, P, hXfin, hXA4, hPnf, hPA4, hXcard, hcov⟩, hN0n⟩ ↦ by
      have hrn : r ≤ n := (le_max_left _ _).trans hN0n
      have hCcov_le : Ccov ≤ (n : ℝ) + 1 := by
        have h1 : (N_cov : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast ((le_max_left N_cov N_nf).trans (le_max_right r _)).trans hN0n
        linarith
      have hCnf_le : Cnf ≤ (n : ℝ) + 1 := by
        have h1 : (N_nf : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast ((le_max_right N_cov N_nf).trans (le_max_right r _)).trans hN0n
        linarith
      exact (cex n).hfail ⟨X, P, r, s, hXfin, hXA4, hrn, hs_le,
        hPnf.mono_const hCnf_le, hPA4, hXcard.trans hCcov_le, hcov⟩
  exact (Ultrafilter.neBot (ultraFilter : Ultrafilter ℕ)).ne
    (Filter.eventually_false_iff_eq_bot.mp hfalse)

/-- Complete proof under standard Lean axioms of
`Group.breuillardGreenTao_cosetNilprogression.{u}` in every
universe `u`. -/
theorem breuillardGreenTao_cosetNilprogression_proof.{u} {K : ℝ} (hK : 1 ≤ K) :
    ∃ (Ccov Cnf : ℝ) (R S : ℕ), 1 ≤ Ccov ∧ 1 ≤ Cnf ∧
      (S : ℤ) ≤ 6 * ⌊Real.logb 2 K⌋ + 6 ∧
      ∀ (G : Type u) [Group G] (A : Set G), A.Finite → IsApproximateSubgroup K A →
        ∃ (X P : Set G) (r s : ℕ),
          X.Finite ∧ X ⊆ A ^ 4 ∧ r ≤ R ∧ s ≤ S ∧
          IsCosetNilprogressionInNormalForm P r s Cnf ∧
          P ⊆ A ^ 4 ∧ (X.ncard : ℝ) ≤ Ccov ∧ A ⊆ X * P :=
  (breuillardGreenTaoCosetNilprogression_iff.mp
    (breuillardGreenTaoCosetNilprogression_of_type_zero.{u}
      breuillardGreenTaoCosetNilprogression_type_zero)) hK

end NormalFormAssembly

end Group

end
