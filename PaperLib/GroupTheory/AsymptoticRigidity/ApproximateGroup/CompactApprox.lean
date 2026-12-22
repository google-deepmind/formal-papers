module

public import PaperLib.RepresentationTheory.Continuous.TraceMetric
public import PaperLib.Topology.LocallyCompactGroupLie.Basic

/-!
# Compact Group Approximation by No-Small-Subgroups Quotients and Quotient Transfers

This module establishes (under standard Lean axioms) foundational lemmas on compact and locally
compact topological
groups needed for the Gleason–Yamabe approximation in the proof of the Breuillard–Green–Tao
theorem:

1. **Operator-norm no-small-subgroups estimate**: if a continuous linear endomorphism `T` on a
   normed space satisfies `‖T ^ (2 ^ j) - 1‖ ≤ 1 / 2` for all `j`, then `T = 1`.
2. **Compact Peter–Weyl NSS approximation**: for every compact Hausdorff topological group `K`
   and every neighborhood `U ∈ 𝓝 (1 : K)`, there exists a closed normal subgroup `N ◁ K` with
   `(N : Set K) ⊆ U` such that `K ⧸ N` has no small subgroups (`HasNoSmallSubgroups (K ⧸ N)`).
3. **Quotient transfers and properness**: quotient topology preservation of `T2Space`,
   `LocallyCompactSpace`, and `FirstCountableTopology`, properness of the quotient map by a
   compact normal subgroup, and compact conjugation-invariant identity neighborhoods.

## Main declarations

* `Group.eq_one_of_pow_two_pow_sub_one_le_half`: elementary `(3 / 2)^j` squaring bound for
  continuous linear endomorphisms near the identity.
* `Group.irrepJointKernel`, `Group.hasNoSmallSubgroups_quotient_irrepJointKernel`:
  for any finite family of `IrrepModel ℂ G`, the joint kernel is closed and normal, and the
  quotient has no small subgroups.
* `Group.exists_compact_normal_hasNoSmallSubgroups_subset`: every identity neighborhood in a
  compact Hausdorff group contains a closed normal subgroup with NSS quotient.
* `Group.t2Space_quotient_of_isClosed`, `Group.locallyCompactSpace_quotient`,
  `Group.firstCountableTopology_quotient`, `Group.isCompact_preimage_quotient_mk`:
  quotient transfers and properness for compact normal kernels.
* `Group.exists_open_symm_nhds_one_conj_subset`, `Group.exists_open_symm_nhds_one_pow_subset`:
  conjugation-invariant and power-shrinking open symmetric identity neighborhoods.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Pointwise Topology

namespace Group

/-! ### Operator-Norm No-Small-Subgroups Estimate -/

section OperatorNSS

/-- If `T` is a continuous linear endomorphism of a normed space over `ℂ` such that every dyadic
power `T ^ (2 ^ j)` stays within operator norm `1 / 2` of `1`, then `T = 1`. -/
theorem eq_one_of_pow_two_pow_sub_one_le_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (hT : ∀ j : ℕ, ‖T ^ (2 ^ j) - 1‖ ≤ (1 / 2 : ℝ)) : T = 1 := by
  have hstep : ∀ S : E →L[ℂ] E, ‖S - 1‖ ≤ (1 / 2 : ℝ) →
      (3 / 2 : ℝ) * ‖S - 1‖ ≤ ‖S ^ 2 - 1‖ := fun S hS ↦ by
    set D : E →L[ℂ] E := S - 1
    have hS_eq : S = 1 + D := by simp [D]
    have hsq : S ^ 2 - 1 = (2 : ℝ) • D + D * D := by
      rw [sq, hS_eq]
      have h1 : (1 + D) * (1 + D) - 1 = D + D + D * D := by
        simp [mul_add, add_mul, add_assoc]
      rw [h1, two_smul]
    have htri : ‖(2 : ℝ) • D‖ - ‖D * D‖ ≤ ‖(2 : ℝ) • D + D * D‖ := by
      have hsub := norm_sub_norm_le ((2 : ℝ) • D) (-(D * D))
      simpa [sub_neg_eq_add, norm_neg] using hsub
    have h2D : ‖(2 : ℝ) • D‖ = 2 * ‖D‖ := by rw [norm_smul, Real.norm_ofNat]
    have hDD : ‖D * D‖ ≤ (1 / 2 : ℝ) * ‖D‖ := by
      calc ‖D * D‖ ≤ ‖D‖ * ‖D‖ := ContinuousLinearMap.opNorm_comp_le D D
        _ ≤ (1 / 2 : ℝ) * ‖D‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg D)
    rw [hsq]
    linarith
  have hind : ∀ j : ℕ, (3 / 2 : ℝ) ^ j * ‖T - 1‖ ≤ ‖T ^ (2 ^ j) - 1‖ := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hpow : T ^ (2 ^ (j + 1)) = (T ^ (2 ^ j)) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [hpow, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (hstep (T ^ (2 ^ j)) (hT j))
  have hzero : ‖T - 1‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖T - 1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    obtain ⟨j, hj⟩ := exists_nat_gt (2 * ((1 / 2 : ℝ) / ‖T - 1‖))
    have hbern : (1 : ℝ) + (j : ℝ) * (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ j := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 2 by norm_num) j
      have h12 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
      rw [h12] at h
      exact h
    have hlt_pow : (1 / 2 : ℝ) / ‖T - 1‖ < (3 / 2 : ℝ) ^ j := by linarith
    have hlt : (1 / 2 : ℝ) < (3 / 2 : ℝ) ^ j * ‖T - 1‖ := by
      rwa [div_lt_iff₀ hpos] at hlt_pow
    linarith [hind j, hT j]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- The joint kernel `⨅ m, ker (Δ m).rep` of a finite family of irreducible unitary models. -/
noncomputable def irrepJointKernel {G : Type*} [Group G] [TopologicalSpace G] {k : ℕ}
    (Δ : Fin k → TauCeti.IrrepModel ℂ G) : Subgroup G :=
  ⨅ m : Fin k, (Δ m).rep.toMonoidHom.ker

/-- The joint kernel of a finite family of unitary models is normal. -/
instance instNormalIrrepJointKernel {G : Type*} [Group G] [TopologicalSpace G] {k : ℕ}
    (Δ : Fin k → TauCeti.IrrepModel ℂ G) : (irrepJointKernel Δ).Normal :=
  Subgroup.normal_iInf_normal fun _ ↦ MonoidHom.normal_ker _

/-- The joint kernel of a finite family of continuous unitary models is closed. -/
theorem isClosed_irrepJointKernel {G : Type*} [Group G] [TopologicalSpace G] {k : ℕ}
    (Δ : Fin k → TauCeti.IrrepModel ℂ G) : IsClosed (irrepJointKernel Δ : Set G) := by
  have heq : (irrepJointKernel Δ : Set G) = ⋂ m : Fin k, (Δ m).rep ⁻¹' {1} := by
    ext g
    simp only [irrepJointKernel, Subgroup.coe_iInf, Set.mem_iInter, SetLike.mem_coe,
      MonoidHom.mem_ker, Set.mem_preimage, Set.mem_singleton_iff]
    rfl
  rw [heq]
  exact isClosed_iInter fun m ↦ isClosed_singleton.preimage (Δ m).continuous_rep

/-- For any finite family `Δ : Fin k → TauCeti.IrrepModel ℂ G` on a topological group `G`, the
quotient `G ⧸ irrepJointKernel Δ` has no small subgroups. -/
theorem hasNoSmallSubgroups_quotient_irrepJointKernel {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {k : ℕ}
    (Δ : Fin k → TauCeti.IrrepModel ℂ G) :
    TopologicalGroup.HasNoSmallSubgroups (G ⧸ irrepJointKernel Δ) := by
  let N := irrepJointKernel Δ
  let V : Set G := ⋂ m : Fin k, {g : G | ‖(Δ m).rep g - 1‖ < (1 / 2 : ℝ)}
  have hVopen : IsOpen V := isOpen_iInter_of_finite fun m ↦
    isOpen_Iio.preimage (((Δ m).continuous_rep.sub continuous_const).norm)
  have h1V : (1 : G) ∈ V := by
    simp only [V, Set.mem_iInter, Set.mem_ofPred_eq, map_one, sub_self, norm_zero]
    intro _; norm_num
  let U : Set (G ⧸ N) := QuotientGroup.mk '' V
  have hUopen : IsOpen U := QuotientGroup.isOpenMap_coe V hVopen
  have h1U : (1 : G ⧸ N) ∈ U := ⟨1, h1V, rfl⟩
  refine ⟨U, hUopen.mem_nhds h1U, fun H hHU ↦ (Subgroup.eq_bot_iff_forall H).mpr fun q hqH ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [QuotientGroup.eq_one_iff]
  refine Subgroup.mem_iInf.mpr fun m ↦ MonoidHom.mem_ker.mpr ?_
  change (Δ m).rep g = 1
  refine eq_one_of_pow_two_pow_sub_one_le_half ((Δ m).rep g) fun j ↦ ?_
  have hqpow : (QuotientGroup.mk (g ^ (2 ^ j)) : G ⧸ N) ∈ H := by
    have : (QuotientGroup.mk g : G ⧸ N) ^ (2 ^ j) = QuotientGroup.mk (g ^ (2 ^ j)) := by
      rw [← QuotientGroup.mk_pow]
    rw [← this]
    exact H.pow_mem hqH (2 ^ j)
  rcases hHU hqpow with ⟨v, hvV, hvg⟩
  have hmemN : v⁻¹ * g ^ (2 ^ j) ∈ N := QuotientGroup.eq.mp hvg
  have hm_eq : (Δ m).rep (g ^ (2 ^ j)) = (Δ m).rep v := by
    have hker : (Δ m).rep (v⁻¹ * g ^ (2 ^ j)) = 1 :=
      MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hmemN m)
    have hmul : (Δ m).rep v * (Δ m).rep (v⁻¹ * g ^ (2 ^ j)) = (Δ m).rep (g ^ (2 ^ j)) := by
      rw [← map_mul, mul_inv_cancel_left]
    rw [hker, mul_one] at hmul
    exact hmul.symm
  have hlt : ‖(Δ m).rep v - 1‖ < (1 / 2 : ℝ) := Set.mem_iInter.mp hvV m
  rw [← map_pow, hm_eq]
  exact le_of_lt hlt

/-- **Compact Peter–Weyl NSS Approximation**: in every compact Hausdorff topological group `K`,
every neighborhood `U ∈ 𝓝 1` contains a closed (hence compact) normal subgroup `N ◁ K` such that
`K ⧸ N` has no small subgroups. -/
theorem exists_compact_normal_hasNoSmallSubgroups_subset {K : Type*} [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    {U : Set K} (hU : U ∈ 𝓝 (1 : K)) :
    ∃ (N : Subgroup K) (_ : N.Normal), IsClosed (N : Set K) ∧ CompactSpace N ∧
      (N : Set K) ⊆ U ∧ TopologicalGroup.HasNoSmallSubgroups (K ⧸ N) := by
  classical
  obtain ⟨U₀, hU₀U, hU₀open, h1U₀⟩ := mem_nhds_iff.mp hU
  have hCcomp : IsCompact (U₀ᶜ) := hU₀open.isClosed_compl.isCompact
  have hex : ∀ x : ↥(U₀ᶜ), ∃ M : TauCeti.IrrepModel ℂ K, M.rep x.val ≠ 1 := fun ⟨x, hx⟩ ↦
    TauCeti.exists_irrepModel_apply_ne_one (fun hx1 : x = 1 ↦ hx (hx1 ▸ h1U₀))
  choose MX hMX_ne using hex
  let V : ↥(U₀ᶜ) → Set K := fun x ↦ {g : K | (MX x).rep g ≠ 1}
  have hVopen : ∀ x : ↥(U₀ᶜ), IsOpen (V x) := fun x ↦
    isOpen_compl_singleton.preimage (MX x).continuous_rep
  have hcov : U₀ᶜ ⊆ ⋃ x : ↥(U₀ᶜ), V x := fun g hg ↦ Set.mem_iUnion.mpr ⟨⟨g, hg⟩, hMX_ne ⟨g, hg⟩⟩
  obtain ⟨S, hScov⟩ := hCcomp.elim_finite_subcover V hVopen hcov
  let e := S.equivFin
  let Δ : Fin S.card → TauCeti.IrrepModel ℂ K := fun m ↦ MX (e.symm m).val
  let N : Subgroup K := irrepJointKernel Δ
  have hNclosed : IsClosed (N : Set K) := isClosed_irrepJointKernel Δ
  have hNcomp : CompactSpace N := isCompact_iff_compactSpace.mp hNclosed.isCompact
  have hNU : (N : Set K) ⊆ U := fun x hxN ↦ hU₀U (by
    by_contra hxU₀
    obtain ⟨y, hyS, hxy⟩ := Set.mem_iUnion₂.mp (hScov hxU₀)
    have hm : (Δ (e ⟨y, hyS⟩)).rep x = 1 :=
      MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hxN (e ⟨y, hyS⟩))
    have hyeq : (e.symm (e ⟨y, hyS⟩)).val = y :=
      congrArg Subtype.val (e.symm_apply_apply ⟨y, hyS⟩)
    exact (hyeq ▸ hxy) hm)
  exact ⟨N, instNormalIrrepJointKernel Δ, hNclosed, hNcomp, hNU,
    hasNoSmallSubgroups_quotient_irrepJointKernel Δ⟩

end OperatorNSS

/-! ### Quotient Transfers, Properness, and Neighborhood Bases -/

section QuotientTransfers

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The quotient of a topological group by a closed normal subgroup is Hausdorff. -/
theorem t2Space_quotient_of_isClosed (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G)) :
    T2Space (G ⧸ N) := by
  have _ : IsClosed (N : Set G) := hN
  infer_instance

/-- The quotient of a locally compact topological group by any subgroup is locally compact. -/
theorem locallyCompactSpace_quotient [LocallyCompactSpace G] (N : Subgroup G) :
    LocallyCompactSpace (G ⧸ N) :=
  IsOpenQuotientMap.locallyCompactSpace
    ⟨QuotientGroup.mk_surjective, QuotientGroup.continuous_mk,
      fun V hV ↦ QuotientGroup.isOpenMap_coe V hV⟩

/-- The quotient of a first-countable topological group by any subgroup is first-countable. -/
theorem firstCountableTopology_quotient [FirstCountableTopology G] (N : Subgroup G) :
    FirstCountableTopology (G ⧸ N) := by
  refine ⟨fun q ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hopen : IsOpenMap (QuotientGroup.mk : G → G ⧸ N) :=
    fun V hV ↦ QuotientGroup.isOpenMap_coe V hV
  have hcont : Continuous (QuotientGroup.mk : G → G ⧸ N) := QuotientGroup.continuous_mk
  obtain ⟨b, hb⟩ := Filter.exists_antitone_basis (𝓝 g)
  have hbasis : (𝓝 (QuotientGroup.mk g : G ⧸ N)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ (QuotientGroup.mk : G → G ⧸ N) '' b n) := by
    refine ⟨fun U ↦ ?_⟩
    constructor
    · intro hU
      obtain ⟨n, hn⟩ := hb.mem_iff.mp (hcont.continuousAt.preimage_mem_nhds hU)
      refine ⟨n, trivial, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hn hx
    · rintro ⟨n, -, hn⟩
      refine Filter.mem_of_superset ?_ hn
      have hnb : b n ∈ 𝓝 g := hb.mem n
      obtain ⟨W, hWb, hWopen, hgW⟩ := mem_nhds_iff.mp hnb
      exact Filter.mem_of_superset ((hopen W hWopen).mem_nhds ⟨g, hgW, rfl⟩)
        (Set.image_mono hWb)
  exact hbasis.isCountablyGenerated

/-- **Properness of compact-kernel quotients**: if `N ◁ G` is a compact normal subgroup, then
the preimage of any compact set `C ⊆ G ⧸ N` under `QuotientGroup.mk` is compact in `G`. -/
theorem isCompact_preimage_quotient_mk (N : Subgroup G) [N.Normal]
    (hNcomp : IsCompact (N : Set G)) {C : Set (G ⧸ N)} (hC : IsCompact C) :
    IsCompact ((QuotientGroup.mk : G → G ⧸ N) ⁻¹' C) := by
  classical
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hUopen hcov ↦ ?_
  let mk : G → G ⧸ N := QuotientGroup.mk
  have hopen : IsOpenMap mk := fun V hV ↦ QuotientGroup.isOpenMap_coe V hV
  have hfiber : ∀ q ∈ C, ∃ s : Finset ι, ∃ W : Set G, IsOpen W ∧ mk ⁻¹' {q} ⊆ W ∧
      W ⊆ ⋃ i ∈ s, U i := fun q hq ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hcoset : mk ⁻¹' {mk g} = g • (N : Set G) := by
      ext x
      simp only [mk, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_smul_set, SetLike.mem_coe]
      constructor
      · intro hx
        have hmem : g⁻¹ * x ∈ N := QuotientGroup.eq.mp hx.symm
        exact ⟨g⁻¹ * x, hmem, by change g * (g⁻¹ * x) = x; group⟩
      · rintro ⟨n, hn, rfl⟩
        exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using N.inv_mem hn)
    have hcomp_fiber : IsCompact (mk ⁻¹' {mk g}) := by
      rw [hcoset]
      exact hNcomp.smul g
    have hcov_fiber : mk ⁻¹' {mk g} ⊆ ⋃ i, U i := fun x hx ↦ hcov (by
      have hxeq : mk x = mk g := Set.mem_singleton_iff.mp hx
      change mk x ∈ C
      rw [hxeq]
      exact hq)
    obtain ⟨s, hs⟩ := hcomp_fiber.elim_finite_subcover U hUopen hcov_fiber
    exact ⟨s, ⋃ i ∈ s, U i, isOpen_biUnion fun i _ ↦ hUopen i, hs, Subset.rfl⟩
  let V : ↥C → Set (G ⧸ N) := fun q ↦
    let W := Classical.choose (Classical.choose_spec (hfiber q.val q.property))
    (mk '' Wᶜ)ᶜ
  have hVopen : ∀ q : ↥C, IsOpen (V q) := fun q ↦ by
    let W := Classical.choose (Classical.choose_spec (hfiber q.val q.property))
    have hWopen : IsOpen W :=
        (Classical.choose_spec (Classical.choose_spec (hfiber q.val q.property))).1
    have hopen_compl : IsOpen ((N : Set G) * Wᶜ)ᶜ := by
      rw [isOpen_iff_mem_nhds]
      intro x hx
      have hprod : (N : Set G) ×ˢ ({x} : Set G) ⊆ (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' W := by
        rintro ⟨n, y⟩ ⟨hn, hy⟩
        obtain rfl : y = x := hy
        by_contra hnot
        exact hx ⟨n, hn, n⁻¹ * y, hnot, by group⟩
      obtain ⟨O₁, O₂, _, hO₂o, hNO₁, hxO₂, hOO⟩ :=
        generalized_tube_lemma hNcomp isCompact_singleton
          (hWopen.preimage (continuous_fst.inv.mul continuous_snd)) hprod
      refine Filter.mem_of_superset (hO₂o.mem_nhds (hxO₂ rfl)) fun y hy ↦ ?_
      rintro ⟨n, hn, w, hw, rfl⟩
      have hmem : n⁻¹ * (n * w) ∈ W := @hOO (n, n * w) ⟨hNO₁ hn, hy⟩
      exact hw (by simpa [mul_assoc] using hmem)
    have hsat : mk ⁻¹' (mk '' Wᶜ) = (N : Set G) * Wᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_compl_iff, Set.mem_mul,
        SetLike.mem_coe]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have h1 : y⁻¹ * x ∈ N := QuotientGroup.eq.mp hyx
        have h2 : y * (y⁻¹ * x) * y⁻¹ ∈ N := ‹N.Normal›.conj_mem (y⁻¹ * x) h1 y
        have hmem : x * y⁻¹ ∈ N := by simpa [mul_assoc] using h2
        exact ⟨x * y⁻¹, hmem, y, hy, by group⟩
      · rintro ⟨n, hn, y, hy, rfl⟩
        refine ⟨y, hy, QuotientGroup.eq.mpr ?_⟩
        have h2 : y⁻¹ * n * y⁻¹⁻¹ ∈ N := ‹N.Normal›.conj_mem n hn y⁻¹
        simpa [mul_assoc] using h2
    have hopen_pre : IsOpen (mk ⁻¹' (mk '' Wᶜ)ᶜ) := by
      rw [Set.preimage_compl, hsat]
      exact hopen_compl
    have hsurj : mk '' (mk ⁻¹' (mk '' Wᶜ)ᶜ) = (mk '' Wᶜ)ᶜ :=
      Set.image_preimage_eq _ QuotientGroup.mk_surjective
    change IsOpen (mk '' Wᶜ)ᶜ
    rw [← hsurj]
    exact hopen _ hopen_pre
  have hqmem : ∀ q : ↥C, q.val ∈ V q := fun q ↦ by
    change q.val ∉ mk '' (Classical.choose (Classical.choose_spec (hfiber q.val q.property)))ᶜ
    rintro ⟨x, hxW, hxq⟩
    have hpre : mk ⁻¹' {q.val} ⊆ Classical.choose (Classical.choose_spec
        (hfiber q.val q.property)) :=
      (Classical.choose_spec (Classical.choose_spec (hfiber q.val q.property))).2.1
    exact hxW (hpre (by simpa [Set.mem_preimage, Set.mem_singleton_iff] using hxq))
  have hcovC : C ⊆ ⋃ q : ↥C, V q := fun q hq ↦ Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hqmem ⟨q, hq⟩⟩
  obtain ⟨F, hFC⟩ := hC.elim_finite_subcover V hVopen hcovC
  refine ⟨F.biUnion fun q ↦ Classical.choose (hfiber q.val q.property), fun x hx ↦ ?_⟩
  obtain ⟨q, hqF, hqx⟩ := Set.mem_iUnion₂.mp (hFC hx)
  have hxW : x ∈ Classical.choose (Classical.choose_spec (hfiber q.val q.property)) := by
    by_contra hxnot
    exact hqx ⟨x, hxnot, rfl⟩
  have hWsub : Classical.choose (Classical.choose_spec (hfiber q.val q.property)) ⊆
      ⋃ i ∈ Classical.choose (hfiber q.val q.property), U i :=
    (Classical.choose_spec (Classical.choose_spec (hfiber q.val q.property))).2.2
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hWsub hxW)
  exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨q, hqF, hi⟩, hxi⟩

/-- Every identity neighborhood `U ∈ 𝓝 1` in a topological group contains a symmetric open
identity neighborhood `V` whose `m`-fold product `V ^ m` lies in `U`. -/
theorem exists_open_symm_nhds_one_pow_subset {U : Set G} (hU : U ∈ 𝓝 (1 : G)) (m : ℕ) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ V⁻¹ = V ∧ V ^ m ⊆ U := by
  induction m generalizing U with
  | zero =>
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, by simp, ?_⟩
    rw [pow_zero]
    exact Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)
  | succ m ih =>
    have hmul : (fun p : G × G ↦ p.1 * p.2) ⁻¹' U ∈ 𝓝 ((1 : G), (1 : G)) :=
      continuous_mul.continuousAt.preimage_mem_nhds (by simpa using hU)
    rcases mem_nhds_prod_iff.mp hmul with ⟨W₁, hW₁, W₂, hW₂, hWprod⟩
    obtain ⟨V₁, hV₁o, h1V₁, hV₁inv, hV₁sub⟩ := ih hW₁
    obtain ⟨V₂, hV₂W₂, hV₂o, h1V₂⟩ := mem_nhds_iff.mp hW₂
    let V : Set G := V₁ ∩ V₂ ∩ V₂⁻¹
    refine ⟨V, (hV₁o.inter hV₂o).inter hV₂o.inv, ⟨⟨h1V₁, h1V₂⟩, by simpa using h1V₂⟩, ?_, ?_⟩
    · ext x
      simp only [V, Set.mem_inv, Set.mem_inter_iff, inv_inv]
      have hinv1 : x⁻¹ ∈ V₁ ↔ x ∈ V₁ := by
        rw [← Set.mem_inv, hV₁inv]
      tauto
    · rw [pow_succ]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have hsubV : V ⊆ V₁ := fun _ hx ↦ hx.1.1
      have ha' : a ∈ V₁ ^ m := Set.pow_subset_pow_left hsubV ha
      exact @hWprod (a, b) ⟨hV₁sub ha', hV₂W₂ hb.1.2⟩

/-- **Compact conjugation-invariant neighborhood shrinking**: given a compact set `C ⊆ G` and
`U ∈ 𝓝 1`, there exists an open symmetric neighborhood `V` of `1` such that `c * v * c⁻¹ ∈ U`
for all `c ∈ C` and `v ∈ V`. -/
theorem exists_open_symm_nhds_one_conj_subset {C : Set G} (hC : IsCompact C)
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ V⁻¹ = V ∧
      ∀ c ∈ C, ∀ v ∈ V, c * v * c⁻¹ ∈ U := by
  obtain ⟨U₀, hU₀U, hU₀open, h1U₀⟩ := mem_nhds_iff.mp hU
  have hcont : Continuous (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) :=
    (continuous_fst.mul continuous_snd).mul continuous_fst.inv
  have hprod : C ×ˢ ({1} : Set G) ⊆ (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) ⁻¹' U₀ := by
    rintro ⟨c, v⟩ ⟨_, hv⟩
    obtain rfl : v = 1 := hv
    simpa using h1U₀
  obtain ⟨O₁, O₂, _, hO₂open, hCO₁, h1O₂, hOO⟩ :=
    generalized_tube_lemma hC isCompact_singleton (hU₀open.preimage hcont) hprod
  let V : Set G := O₂ ∩ O₂⁻¹
  refine ⟨V, hO₂open.inter hO₂open.inv, ⟨h1O₂ rfl, by simpa using h1O₂ rfl⟩, ?_, fun c hc v hv ↦ ?_⟩
  · ext x; simp [V, and_comm]
  · exact hU₀U (@hOO (c, v) ⟨hCO₁ hc, hv.1⟩)

/-- **Conjugation-invariant identity neighborhood for a compact subgroup**: given a compact
subgroup `K ≤ G` and `U ∈ 𝓝 1`, there exists a `K`-conjugation-invariant open symmetric
neighborhood `V` of `1` contained in `U`. -/
theorem exists_open_symm_nhds_one_conj_invariant_subset {K : Subgroup G}
    (hK : IsCompact (K : Set G)) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ V⁻¹ = V ∧ V ⊆ U ∧
      ∀ k ∈ K, ∀ v ∈ V, k * v * k⁻¹ ∈ V := by
  obtain ⟨W, hWopen, h1W, hWinv, hWconj⟩ := exists_open_symm_nhds_one_conj_subset hK hU
  let V : Set G := ⋃ k ∈ (K : Set G), (fun x : G ↦ k * x * k⁻¹) '' W
  have hVopen : IsOpen V := isOpen_biUnion fun k _ ↦ by
    let hhomeo : Homeomorph G G := (Homeomorph.mulLeft k).trans (Homeomorph.mulRight k⁻¹)
    exact hhomeo.isOpenMap W hWopen
  have h1V : (1 : G) ∈ V := Set.mem_iUnion₂.mpr ⟨1, K.one_mem, 1, h1W, by simp⟩
  have hVinv : V⁻¹ = V := by
    ext x
    simp only [V, Set.mem_inv, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨k, hk, w, hw, hEq⟩
      refine ⟨k, hk, w⁻¹, by rwa [← Set.mem_inv, hWinv], ?_⟩
      have hx : x = (k * w * k⁻¹)⁻¹ := inv_eq_iff_eq_inv.mp hEq.symm
      rw [hx]; group
    · rintro ⟨k, hk, w, hw, rfl⟩
      refine ⟨k, hk, w⁻¹, by rwa [← Set.mem_inv, hWinv], ?_⟩
      group
  have hVU : V ⊆ U := by
    rintro _ hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨k, hk, w, hw, rfl⟩
    exact hWconj k hk w hw
  refine ⟨V, hVopen, h1V, hVinv, hVU, fun k hk v hv ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp hv with ⟨k', hk', w, hw, rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨k * k', K.mul_mem hk hk', w, hw, ?_⟩
  group

end QuotientTransfers

end Group
