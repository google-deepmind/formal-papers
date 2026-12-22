module

public import PaperLib.Analysis.Complex.EntireFunction.Weierstrass
public import Mathlib.RingTheory.Bezout
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

import PaperLib.Analysis.Complex.MittagLeffler
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Analysis.Meromorphic.PrincipalPart

/-!
# Helmer's Theorem, Bézout Structure, and Integral Closure of Entire Functions

This module establishes the ideal-theoretic structure of `Complex.EntireFunction` ($\mathcal{O}
(\mathbb{C})$):

1. **Helmer's theorem**: any two entire functions $f, g$ with disjoint zero sets satisfy a Bézout
   coprime identity $u f + v g = 1$ in $\mathcal{O}(\mathbb{C})$
   (`Complex.EntireFunction.exists_mul_add_mul_eq_one_of_disjoint_zeroSet` and
   `Complex.EntireFunction.isCoprime_iff_disjoint_zeroSet`).
2. **Bézout domain and GCD structure**: every $2$-generated ideal $(f, g)$ is principal, generated
   by an entire function whose vanishing order at each $z \in \mathbb{C}$ equals
   $\min(o(f, z), o(g, z))$ (`Complex.EntireFunction.exists_gcd_eq`,
   `Complex.EntireFunction.instIsBezout`), and consequently $\mathcal{O}(\mathbb{C})$ is integrally
   closed (`Complex.EntireFunction.instIsIntegrallyClosed`).
3. **Subdivisor extraction and prime/irreducible characterization**: zero-set subset splitting and
   arbitrary bounded-order divisor extraction (`Complex.EntireFunction.exists_factor_of_orderAt_le`,
   `Complex.EntireFunction.exists_split_zeroSet`), together with the exact classification of
   irreducible and prime entire functions as associates of linear factors $z - a$
   (`Complex.EntireFunction.irreducible_iff_associated_coord_sub`,
   `Complex.EntireFunction.irreducible_iff_zeroSet_eq_singleton`,
   `Complex.EntireFunction.irreducible_iff_prime`).
4. **Non-Noetherian and non-factorial structure**: explicit non-stabilizing chains and witnesses
   showing that `Complex.EntireFunction` is neither Noetherian, a PID, a UFD, nor a
   `WfDvdMonoid`.

## Main declarations

* `Complex.EntireFunction.dense_compl_zeroSet`
* `Complex.EntireFunction.exists_mul_add_mul_eq_one_of_disjoint_zeroSet`,
  `Complex.EntireFunction.isCoprime_iff_disjoint_zeroSet`
* `Complex.EntireFunction.exists_gcd_eq`, `Complex.EntireFunction.instIsBezout`,
  `Complex.EntireFunction.instIsIntegrallyClosed`
* `Complex.EntireFunction.isClosed_and_isDiscrete_of_subset_zeroSet`,
  `Complex.EntireFunction.exists_factor_of_orderAt_le`,
  `Complex.EntireFunction.exists_split_zeroSet`
* `Complex.EntireFunction.irreducible_iff_associated_coord_sub`,
  `Complex.EntireFunction.irreducible_iff_zeroSet_eq_singleton`,
  `Complex.EntireFunction.irreducible_iff_prime`
* `Complex.EntireFunction.not_isNoetherianRing`,
  `Complex.EntireFunction.not_isPrincipalIdealRing`,
  `Complex.EntireFunction.not_uniqueFactorizationMonoid`,
  `Complex.EntireFunction.not_wfDvdMonoid`
* `Complex.EntireFunction.irreducible_coord_sub`,
  `Complex.EntireFunction.isCoprime_coord_sub`,
  `Complex.EntireFunction.not_isUnit_sinePi`

## References

* Béchir Amri, *On the structure of the ring of integer-valued entire functions*,
  arXiv:2110.12872 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped nonZeroDivisors

namespace Complex.EntireFunction

section HelmerAndBezout

/-- The complement of the zero set of any nonzero entire function is dense in $\mathbb{C}$. -/
theorem dense_compl_zeroSet {f : EntireFunction} (hf : f ≠ 0) : Dense (f.zeroSet)ᶜ := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  by_contra hinter
  rw [Set.not_nonempty_iff_eq_empty] at hinter
  have hU_sub : U ⊆ f.zeroSet := by
    intro z hzU
    by_contra hnot
    have hz_mem : z ∈ U ∩ (f.zeroSet)ᶜ := ⟨hzU, hnot⟩
    rw [hinter] at hz_mem
    exact hz_mem
  obtain ⟨z₀, hz₀⟩ := hUne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  exact hf (eq_zero_of_eqOn_ball hr_pos fun z hz ↦ (mem_zeroSet_iff).mp (hU_sub (hr_sub hz)))

private lemma eventually_ne_zero_nhdsNE {f : EntireFunction} (hf : f ≠ 0) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := by
  rcases (f.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp hzero
    exact False.elim (hf (eq_zero_of_eqOn_ball hr_pos hball))
  · exact hne

private lemma entire_of_eventuallyEq_analyticAt {g₀ : ℂ → ℂ} (hg₀_mer : MeromorphicOn g₀ univ)
    (hg₀_an : ∀ z : ℂ, ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ g₀ =ᶠ[𝓝[≠] z] h) :
    ∃ g : EntireFunction, ∀ z : ℂ, AnalyticAt ℂ g₀ z → g z = g₀ z := by
  let g₁ := toMeromorphicNFOn g₀ univ
  have hg₁_nf : MeromorphicNFOn g₁ univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have hg₁_an : AnalyticOnNhd ℂ g₁ univ := by
    intro z _
    obtain ⟨h, hh_an, hh_eq⟩ := hg₀_an z
    have h1 : g₁ =ᶠ[𝓝[≠] z] h :=
      (hg₀_mer.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)).trans hh_eq
    have hord : 0 ≤ meromorphicOrderAt g₁ z := by
      rw [meromorphicOrderAt_congr h1]
      exact hh_an.meromorphicOrderAt_nonneg
    exact (hg₁_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp hord
  refine ⟨⟨g₁, fun z ↦ (hg₁_an z (mem_univ z)).differentiableAt⟩, fun z hz_an ↦ ?_⟩
  have h1 : g₁ =ᶠ[𝓝[≠] z] g₀ := hg₀_mer.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
  exact (((hg₁_an z (mem_univ z)).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hz_an.continuousAt).mp h1).eq_of_nhds

/-- **Helmer's theorem**: for any two entire functions $f, g$ with disjoint zero sets, there exist
entire functions $u, v$ satisfying $u f + v g = 1$. -/
theorem exists_mul_add_mul_eq_one_of_disjoint_zeroSet {f g : EntireFunction}
    (hfg : Disjoint f.zeroSet g.zeroSet) :
    ∃ u v : EntireFunction, u * f + v * g = 1 := by
  by_cases hf0 : f = 0
  · subst hf0
    have hg_ne : ∀ z : ℂ, g z ≠ 0 := fun z hgz ↦
      Set.disjoint_left.mp hfg (mem_zeroSet_iff.mpr rfl) (mem_zeroSet_iff.mpr hgz)
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp (isUnit_iff.mpr hg_ne)
    exact ⟨0, v, by rw [zero_mul, zero_add, mul_comm, hv]⟩
  by_cases hg0 : g = 0
  · subst hg0
    have hf_ne : ∀ z : ℂ, f z ≠ 0 := fun z hfz ↦
      Set.disjoint_left.mp hfg (mem_zeroSet_iff.mpr hfz) (mem_zeroSet_iff.mpr rfl)
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (isUnit_iff.mpr hf_ne)
    exact ⟨u, 0, by rw [zero_mul, add_zero, mul_comm, hu]⟩
  let S : Set ℂ := f.zeroSet
  have hclosed : IsClosed (((↑) : ↥(univ : Set ℂ) → ℂ) ⁻¹' S) :=
    f.isClosed_zeroSet.preimage continuous_subtypeVal
  have hdisc : IsDiscrete S := f.isDiscrete_zeroSet hf0
  let invFG : ℂ → ℂ := fun z ↦ (f z * g z)⁻¹
  have hinvFG_mer : ∀ z : ℂ, MeromorphicAt invFG z := fun z ↦
    ((f.analyticAt z).mul (g.analyticAt z)).meromorphicAt.inv
  let Q : ℂ → Polynomial ℂ := fun a ↦
    TauCeti.meromorphicGerms.principalPart (TauCeti.meromorphicGerms.mk invFG (hinvFG_mer a))
  obtain ⟨m, hm_real, hm_mer⟩ :=
    Complex.exists_realizesPrincipalPartsOn isOpen_univ (subset_univ S) hclosed hdisc Q
  let u₀ : ℂ → ℂ := fun z ↦ (f z)⁻¹ - g z * m z
  let v₀ : ℂ → ℂ := fun z ↦ f z * m z
  have hu₀_mer : MeromorphicOn u₀ univ := fun z _ ↦
    ((f.analyticAt z).meromorphicAt.inv).sub
      ((g.analyticAt z).meromorphicAt.mul (hm_mer z (mem_univ z)))
  have hv₀_mer : MeromorphicOn v₀ univ := fun z _ ↦
    (f.analyticAt z).meromorphicAt.mul (hm_mer z (mem_univ z))
  have hm_compl : ∀ z : ℂ, z ∉ S → AnalyticAt ℂ m z := by
    intro z hzS
    have hz_open : univ \ S ∈ 𝓝 z :=
      (isOpen_univ.sdiff f.isClosed_zeroSet).mem_nhds ⟨mem_univ z, hzS⟩
    exact ((Complex.realizesPrincipalPartsOn_iff.mp hm_real).1.mono
      (subset_refl _)).analyticAt hz_open
  have huv_an : ∀ z : ℂ,
      (∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ u₀ =ᶠ[𝓝[≠] z] h) ∧
      (∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ v₀ =ᶠ[𝓝[≠] z] h) := by
    intro z
    by_cases hzS : z ∈ S
    · have hgz_ne : g z ≠ 0 := fun hgz ↦
        Set.disjoint_left.mp hfg hzS (mem_zeroSet_iff.mpr hgz)
      obtain ⟨V, hVo, hzV, _, r, hr_diff, hEq⟩ :=
        (Complex.realizesPrincipalPartsOn_iff.mp hm_real).2 z hzS
      have hr_an : AnalyticAt ℂ r z := hr_diff.analyticAt (hVo.mem_nhds hzV)
      obtain ⟨h_loc, hh_an, hh_eq⟩ :=
        TauCeti.meromorphicGerms.exists_analyticAt_coe_sub_evalInvSub_principalPart
          (TauCeti.meromorphicGerms.mk invFG (hinvFG_mer z))
      rw [AddSubgroupClass.coe_sub, TauCeti.meromorphicGerms.coe_mk, Polynomial.coe_evalInvSub,
        ← Germ.coe_sub, Germ.coe_eq] at hh_eq
      have hm_nhds : m =ᶠ[𝓝[≠] z] fun w ↦ Complex.principalPartFun z (Q z) w + r w := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hzV), self_mem_nhdsWithin]
          with w hwV hwne
        exact hEq w ⟨hwV, hwne⟩
      have hm_diff : m =ᶠ[𝓝[≠] z] fun w ↦ invFG w + (r w - h_loc w) := by
        filter_upwards [hm_nhds, hh_eq] with w hmw hhw
        have hhw' : invFG w - Complex.principalPartFun z (Q z) w = h_loc w := by
          simpa [Complex.principalPartFun_apply] using hhw
        rw [hmw]
        calc Complex.principalPartFun z (Q z) w + r w
            = invFG w + (r w - (invFG w - Complex.principalPartFun z (Q z) w)) := by ring
          _ = invFG w + (r w - h_loc w) := by rw [hhw']
      have hf_ne : ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := eventually_ne_zero_nhdsNE hf0 z
      have hg_ne : ∀ᶠ w in 𝓝[≠] z, g w ≠ 0 :=
        mem_nhdsWithin_of_mem_nhds (g.continuous.continuousAt.eventually_ne hgz_ne)
      refine ⟨⟨fun w ↦ -(g w * (r w - h_loc w)),
          ((g.analyticAt z).mul (hr_an.sub hh_an)).neg, ?_⟩,
        ⟨fun w ↦ (g w)⁻¹ + f w * (r w - h_loc w),
          ((g.analyticAt z).inv hgz_ne).add ((f.analyticAt z).mul (hr_an.sub hh_an)), ?_⟩⟩
      · filter_upwards [hm_diff, hf_ne, hg_ne] with w hmw hfw hgw
        dsimp only [u₀]
        rw [hmw]
        dsimp only [invFG]
        field_simp [hfw, hgw]
        ring
      · filter_upwards [hm_diff, hf_ne, hg_ne] with w hmw hfw hgw
        dsimp only [v₀]
        rw [hmw]
        dsimp only [invFG]
        field_simp [hfw, hgw]
    · have hfz_ne : f z ≠ 0 := fun hfz ↦ hzS (mem_zeroSet_iff.mpr hfz)
      have hm_an : AnalyticAt ℂ m z := hm_compl z hzS
      refine ⟨⟨u₀, ((f.analyticAt z).inv hfz_ne).sub ((g.analyticAt z).mul hm_an),
          EventuallyEq.rfl⟩,
        ⟨v₀, (f.analyticAt z).mul hm_an, EventuallyEq.rfl⟩⟩
  obtain ⟨u, hu_eq⟩ := entire_of_eventuallyEq_analyticAt hu₀_mer (fun z ↦ (huv_an z).1)
  obtain ⟨v, hv_eq⟩ := entire_of_eventuallyEq_analyticAt hv₀_mer (fun z ↦ (huv_an z).2)
  refine ⟨u, v, ?_⟩
  have heq_open : EqOn ((u * f + v * g : EntireFunction) : ℂ → ℂ) (fun _ ↦ (1 : ℂ)) Sᶜ := by
    intro z hzS
    have hfz_ne : f z ≠ 0 := fun hfz ↦ hzS (mem_zeroSet_iff.mpr hfz)
    have hm_an : AnalyticAt ℂ m z := hm_compl z hzS
    have hu_an : AnalyticAt ℂ u₀ z :=
      ((f.analyticAt z).inv hfz_ne).sub ((g.analyticAt z).mul hm_an)
    have hv_an : AnalyticAt ℂ v₀ z := (f.analyticAt z).mul hm_an
    change u z * f z + v z * g z = 1
    rw [hu_eq z hu_an, hv_eq z hv_an]
    dsimp only [u₀, v₀]
    field_simp [hfz_ne]
    ring
  ext z
  exact heq_open.closure (u * f + v * g).continuous continuous_const
    ((dense_compl_zeroSet hf0).closure_eq ▸ mem_univ z)

/-- Two entire functions are coprime in `Complex.EntireFunction` if and only if their zero sets are
disjoint. -/
theorem isCoprime_iff_disjoint_zeroSet {f g : EntireFunction} :
    IsCoprime f g ↔ Disjoint f.zeroSet g.zeroSet := by
  refine ⟨fun ⟨u, v, huv⟩ ↦ Set.disjoint_left.mpr fun z hzf hzg ↦ ?_,
    exists_mul_add_mul_eq_one_of_disjoint_zeroSet⟩
  have h1 : (u * f + v * g) z = (1 : EntireFunction) z :=
    congrArg (fun h : EntireFunction ↦ h z) huv
  rw [add_apply, mul_apply, mul_apply, (mem_zeroSet_iff).mp hzf, (mem_zeroSet_iff).mp hzg,
    mul_zero, mul_zero, add_zero, one_apply] at h1
  exact zero_ne_one h1

/-- Every pair of entire functions $f, g$ generates a principal ideal $(f, g) = (d)$ whose generator
$d$ has vanishing order $\min(o(f, z), o(g, z))$ at every $z \in \mathbb{C}$. -/
theorem exists_gcd_eq (f g : EntireFunction) :
    ∃ d : EntireFunction,
      Ideal.span {f, g} = Ideal.span {d} ∧
      ∀ z : ℂ, d.orderAt z = min (f.orderAt z) (g.orderAt z) := by
  by_cases hf0 : f = 0
  · refine ⟨g, ?_, fun z ↦ ?_⟩
    · subst hf0
      ext h
      simp [Ideal.mem_span_singleton]
    · simp [hf0]
  by_cases hg0 : g = 0
  · refine ⟨f, ?_, fun z ↦ ?_⟩
    · subst hg0
      ext h
      simp [Ideal.mem_span_singleton]
    · simp [hg0]
  let m : ℂ → ℕ := fun z ↦ min (f.orderAt z).toNat (g.orderAt z).toNat
  have hsupp_eq : Function.support m = f.zeroSet ∩ g.zeroSet := by
    ext z
    simp only [Function.mem_support, ne_eq, mem_inter_iff, mem_zeroSet_iff, m]
    have hmf : (f.orderAt z).toNat ≠ 0 ↔ f z = 0 := by
      rw [← orderAt_pos_iff]
      obtain ⟨nf, hnf⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hf0 z)
      rw [← hnf, ENat.toNat_natCast]
      exact ⟨fun h ↦ by exact_mod_cast Nat.pos_of_ne_zero h,
        fun h ↦ Nat.ne_of_gt (by exact_mod_cast h)⟩
    have hmg : (g.orderAt z).toNat ≠ 0 ↔ g z = 0 := by
      rw [← orderAt_pos_iff]
      obtain ⟨ng, hng⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hg0 z)
      rw [← hng, ENat.toNat_natCast]
      exact ⟨fun h ↦ by exact_mod_cast Nat.pos_of_ne_zero h,
        fun h ↦ Nat.ne_of_gt (by exact_mod_cast h)⟩
    rw [← ne_eq, ← Nat.pos_iff_ne_zero, lt_min_iff, Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero,
      hmf, hmg]
  have hclosed : IsClosed (Function.support m) := by
    rw [hsupp_eq]
    exact f.isClosed_zeroSet.inter g.isClosed_zeroSet
  have hdisc : IsDiscrete (Function.support m) := by
    rw [hsupp_eq]
    exact (f.isDiscrete_zeroSet hf0).mono inter_subset_left
  obtain ⟨d, hd0, hd_ord⟩ := exists_orderAt_eq hclosed hdisc
  have hd_min : ∀ z : ℂ, d.orderAt z = min (f.orderAt z) (g.orderAt z) := by
    intro z
    rw [hd_ord z]
    obtain ⟨nf, hnf⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hf0 z)
    obtain ⟨ng, hng⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hg0 z)
    dsimp only [m]
    rw [← hnf, ← hng, ENat.toNat_natCast, ENat.toNat_natCast]
    norm_cast
  have hdf : d ∣ f := (dvd_iff_forall_orderAt_le hd0).mpr fun z ↦
    (hd_min z).symm ▸ min_le_left _ _
  have hdg : d ∣ g := (dvd_iff_forall_orderAt_le hd0).mpr fun z ↦
    (hd_min z).symm ▸ min_le_right _ _
  obtain ⟨f₁, hf₁⟩ := hdf
  obtain ⟨g₁, hg₁⟩ := hdg
  have hdisj : Disjoint f₁.zeroSet g₁.zeroSet := by
    rw [Set.disjoint_left]
    intro z hzf hzg
    have hord_f₁ : 0 < f₁.orderAt z := orderAt_pos_iff.mpr ((mem_zeroSet_iff).mp hzf)
    have hord_g₁ : 0 < g₁.orderAt z := orderAt_pos_iff.mpr ((mem_zeroSet_iff).mp hzg)
    obtain ⟨nd, hnd⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hd0 z)
    have hord_f : f.orderAt z = d.orderAt z + f₁.orderAt z := by rw [hf₁, orderAt_mul]
    have hord_g : g.orderAt z = d.orderAt z + g₁.orderAt z := by rw [hg₁, orderAt_mul]
    have hmin_eq : min (f.orderAt z) (g.orderAt z) = d.orderAt z := (hd_min z).symm
    rcases le_total (f₁.orderAt z) (g₁.orderAt z) with hle | hle
    · have hf_le : f.orderAt z ≤ g.orderAt z := by
        rw [hord_f, hord_g]
        gcongr
      rw [min_eq_left hf_le, hord_f, ← hnd] at hmin_eq
      have hf₁0 : f₁ ≠ 0 := fun h0 ↦ hf0 (by rw [hf₁, h0, mul_zero])
      have : f₁.orderAt z = 0 := by
        obtain ⟨n₁, hn₁⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hf₁0 z)
        rw [← hn₁] at hmin_eq ⊢
        have : nd + n₁ = nd := WithTop.coe_injective (by exact_mod_cast hmin_eq)
        have : n₁ = 0 := by omega
        simp [this]
      exact (ne_of_gt hord_f₁) this
    · have hg_le : g.orderAt z ≤ f.orderAt z := by
        rw [hord_f, hord_g]
        gcongr
      rw [min_eq_right hg_le, hord_g, ← hnd] at hmin_eq
      have hg₁0 : g₁ ≠ 0 := fun h0 ↦ hg0 (by rw [hg₁, h0, mul_zero])
      have : g₁.orderAt z = 0 := by
        obtain ⟨n₁, hn₁⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hg₁0 z)
        rw [← hn₁] at hmin_eq ⊢
        have : nd + n₁ = nd := WithTop.coe_injective (by exact_mod_cast hmin_eq)
        have : n₁ = 0 := by omega
        simp [this]
      exact (ne_of_gt hord_g₁) this
  obtain ⟨u, v, huv⟩ := exists_mul_add_mul_eq_one_of_disjoint_zeroSet hdisj
  refine ⟨d, le_antisymm ?_ ?_, hd_min⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.mem_span_singleton.mpr ⟨f₁, hf₁⟩, Ideal.mem_span_singleton.mpr ⟨g₁, hg₁⟩⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_pair]
    refine ⟨u, v, ?_⟩
    calc u * f + v * g = u * (d * f₁) + v * (d * g₁) := by rw [← hf₁, ← hg₁]
      _ = d * (u * f₁ + v * g₁) := by ring
      _ = d * 1 := by rw [huv]
      _ = d := mul_one d

/-- `Complex.EntireFunction` is a Bézout domain: every finitely generated ideal is principal. -/
instance instIsBezout : IsBezout EntireFunction :=
  IsBezout.iff_span_pair_isPrincipal.mpr fun f g ↦ by
    obtain ⟨d, hd, _⟩ := exists_gcd_eq f g
    rw [hd]
    exact ⟨⟨d, rfl⟩⟩

private theorem isIntegrallyClosed_of_isBezout {R : Type*} [CommRing R] [IsDomain R] [IsBezout R] :
    IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective R x
  rw [← hab] at hx ⊢
  obtain ⟨d, hd⟩ := IsBezout.span_pair_isPrincipal a b
  have hd_eq : Ideal.span {a, b} = Ideal.span {d} := hd
  have hd0 : d ≠ 0 := by
    intro h0
    have hb_mem : b ∈ Ideal.span {d} := hd_eq ▸ Ideal.subset_span (by simp)
    rw [h0, Ideal.span_singleton_zero, Ideal.mem_bot] at hb_mem
    exact nonZeroDivisors.ne_zero hb hb_mem
  obtain ⟨a₁, ha₁⟩ :=
    Ideal.mem_span_singleton.mp (hd_eq ▸ Ideal.subset_span (by simp) : a ∈ Ideal.span {d})
  obtain ⟨b₁, hb₁⟩ :=
    Ideal.mem_span_singleton.mp (hd_eq ▸ Ideal.subset_span (by simp) : b ∈ Ideal.span {d})
  have hd_mem : d ∈ Ideal.span {a, b} := hd_eq ▸ Ideal.mem_span_singleton_self d
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hd_mem
  have hcop : IsCoprime a₁ b₁ := by
    refine ⟨u, v, mul_left_cancel₀ hd0 ?_⟩
    calc d * (u * a₁ + v * b₁) = u * (d * a₁) + v * (d * b₁) := by ring
      _ = u * a + v * b := by rw [← ha₁, ← hb₁]
      _ = d * 1 := by rw [huv, mul_one]
  have hb₁_ne : b₁ ≠ 0 := fun h0 ↦
    nonZeroDivisors.ne_zero hb (by rw [hb₁, h0, mul_zero])
  have hx_eq : algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b =
      algebraMap R (FractionRing R) a₁ / algebraMap R (FractionRing R) b₁ := by
    have hd_map : algebraMap R (FractionRing R) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hd0
    rw [ha₁, hb₁, map_mul, map_mul, mul_div_mul_left _ _ hd_map]
  rw [hx_eq] at hx ⊢
  obtain ⟨p, hp_monic, hp_eval⟩ := hx
  let n := p.natDegree
  have hmul0 : (algebraMap R (FractionRing R) b₁) ^ n *
      Polynomial.eval₂ (algebraMap R (FractionRing R))
        (algebraMap R (FractionRing R) a₁ / algebraMap R (FractionRing R) b₁) p = 0 := by
    rw [hp_eval, mul_zero]
  have hb₁_map : algebraMap R (FractionRing R) b₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hb₁_ne
  have hsum_eq : (algebraMap R (FractionRing R) b₁) ^ n *
      Polynomial.eval₂ (algebraMap R (FractionRing R))
        (algebraMap R (FractionRing R) a₁ / algebraMap R (FractionRing R) b₁) p =
      algebraMap R (FractionRing R)
        (∑ i ∈ Finset.range (n + 1), p.coeff i * a₁ ^ i * b₁ ^ (n - i)) := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [map_mul, map_mul, map_pow, map_pow, div_pow]
    have hpow : (algebraMap R (FractionRing R) b₁) ^ n =
        (algebraMap R (FractionRing R) b₁) ^ i *
          (algebraMap R (FractionRing R) b₁) ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hin]
    rw [hpow]
    have hpow_ne : (algebraMap R (FractionRing R) b₁) ^ i ≠ 0 := pow_ne_zero i hb₁_map
    field_simp [hpow_ne]
  rw [hsum_eq, ← map_zero (algebraMap R (FractionRing R))] at hmul0
  have hR_eq := IsFractionRing.injective R (FractionRing R) hmul0
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hp_monic.coeff_natDegree, one_mul]
    at hR_eq
  have hdvd_pow : b₁ ∣ a₁ ^ n := by
    have hneg : a₁ ^ n = -(∑ i ∈ Finset.range n, p.coeff i * a₁ ^ i * b₁ ^ (n - i)) :=
      eq_neg_of_add_eq_zero_right hR_eq
    rw [hneg]
    refine dvd_neg.mpr (Finset.dvd_sum fun i hi ↦ ?_)
    have hin : 0 < n - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
    exact dvd_mul_of_dvd_right (dvd_pow_self b₁ hin.ne') _
  have hub₁ : IsUnit b₁ := (hcop.pow_left (m := n)).symm.isUnit_of_dvd hdvd_pow
  obtain ⟨u₁, hu₁⟩ := hub₁
  refine ⟨a₁ * ↑u₁⁻¹, ?_⟩
  rw [eq_div_iff hb₁_map, ← map_mul, mul_assoc, ← hu₁, Units.inv_mul, mul_one]

/-- `Complex.EntireFunction` is an integrally closed domain. -/
instance instIsIntegrallyClosed : IsIntegrallyClosed EntireFunction :=
  isIntegrallyClosed_of_isBezout

end HelmerAndBezout

section SubdivisorsAndIrreducibles

/-- Any subset of the zero set of a nonzero entire function is closed and discrete in
$\mathbb{C}$. -/
theorem isClosed_and_isDiscrete_of_subset_zeroSet {f : EntireFunction} (hf : f ≠ 0) {S : Set ℂ}
    (hS : S ⊆ f.zeroSet) : IsClosed S ∧ IsDiscrete S := by
  refine ⟨?_, (f.isDiscrete_zeroSet hf).mono hS⟩
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hzS
  by_cases hzf : z ∈ f.zeroSet
  · obtain ⟨U, hUo, hUf⟩ := (isDiscrete_iff_forall_mem_exists_isOpen.mp (f.isDiscrete_zeroSet hf))
      z hzf
    have hzU : z ∈ U := by
      have : z ∈ U ∩ f.zeroSet := hUf ▸ Set.mem_singleton z
      exact this.1
    refine ⟨U, fun w hwU hwS ↦ ?_, hUo, hzU⟩
    have hw_eq : w = z := by
      have : w ∈ U ∩ f.zeroSet := ⟨hwU, hS hwS⟩
      rw [hUf] at this
      exact this
    exact hzS (hw_eq ▸ hwS)
  · refine ⟨(f.zeroSet)ᶜ, fun _ hw hws ↦ hw (hS hws), f.isClosed_zeroSet.isOpen_compl, hzf⟩

/-- **Subdivisor extraction by multiplicity**: for any nonzero entire function $f$ and any order
assignment $m : \mathbb{C} \to \mathbb{N}$ bounded pointwise by $f.\mathrm{orderAt}$, there exist
nonzero entire functions $d, q$ with $f = d \cdot q$ and $d.\mathrm{orderAt}\ z = m(z)$ everywhere
on $\mathbb{C}$. -/
theorem exists_factor_of_orderAt_le {f : EntireFunction} (hf : f ≠ 0) {m : ℂ → ℕ}
    (hm : ∀ z : ℂ, (m z : ℕ∞) ≤ f.orderAt z) :
    ∃ d q : EntireFunction, f = d * q ∧ d ≠ 0 ∧ q ≠ 0 ∧ ∀ z : ℂ, d.orderAt z = m z := by
  have hsupp_sub : Function.support m ⊆ f.zeroSet := by
    intro z hz
    rw [Function.mem_support, ne_eq] at hz
    rw [mem_zeroSet_iff, ← orderAt_pos_iff]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.pos_of_ne_zero hz) (hm z)
  obtain ⟨hclosed, hdisc⟩ := isClosed_and_isDiscrete_of_subset_zeroSet hf hsupp_sub
  obtain ⟨d, hd0, hd_ord⟩ := exists_orderAt_eq hclosed hdisc
  have hdf : d ∣ f := (dvd_iff_forall_orderAt_le hd0).mpr fun z ↦ (hd_ord z).symm ▸ hm z
  obtain ⟨q, hfq⟩ := hdf
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hfq
    exact hf hfq
  exact ⟨d, q, hfq, hd0, hq0, hd_ord⟩

/-- **Zero-set subset factorization**: for any nonzero entire function $f$ and any subset
$A \subseteq f.\mathrm{zeroSet}$, there exist nonzero entire functions $d, q$ with $f = d \cdot q$,
$d.\mathrm{zeroSet} = A$, $q.\mathrm{zeroSet} = f.\mathrm{zeroSet} \setminus A$,
$d.\mathrm{orderAt}\ z = f.\mathrm{orderAt}\ z$ for $z \in A$, and $q.\mathrm{orderAt}\ z =
f.\mathrm{orderAt}\ z$ for $z \notin A$. -/
theorem exists_split_zeroSet {f : EntireFunction} (hf : f ≠ 0) {A : Set ℂ} (hA : A ⊆ f.zeroSet) :
    ∃ d q : EntireFunction,
      f = d * q ∧ d ≠ 0 ∧ q ≠ 0 ∧
      d.zeroSet = A ∧ q.zeroSet = f.zeroSet \ A ∧
      (∀ z ∈ A, d.orderAt z = f.orderAt z) ∧
      (∀ z ∉ A, q.orderAt z = f.orderAt z) := by
  classical
  let m : ℂ → ℕ := fun z ↦ if z ∈ A then (f.orderAt z).toNat else 0
  have hm : ∀ z : ℂ, (m z : ℕ∞) ≤ f.orderAt z := by
    intro z
    dsimp only [m]
    split_ifs with hzA
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hf z)
      rw [← hn, ENat.toNat_natCast]
    · exact bot_le
  obtain ⟨d, q, hfq, hd0, hq0, hd_ord⟩ := exists_factor_of_orderAt_le hf hm
  have hd_eq : ∀ z ∈ A, d.orderAt z = f.orderAt z := by
    intro z hzA
    rw [hd_ord z]
    dsimp only [m]
    simp only [hzA, ↓reduceIte]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hf z)
    rw [← hn, ENat.toNat_natCast]
  have hd_not : ∀ z ∉ A, d.orderAt z = 0 := by
    intro z hzA
    rw [hd_ord z]
    dsimp only [m]
    simp only [hzA, ↓reduceIte, Nat.cast_zero]
  have hq_not : ∀ z ∉ A, q.orderAt z = f.orderAt z := by
    intro z hzA
    have hmul : f.orderAt z = d.orderAt z + q.orderAt z := by rw [hfq, orderAt_mul]
    rw [hmul, hd_not z hzA, zero_add]
  have hq_in : ∀ z ∈ A, q.orderAt z = 0 := by
    intro z hzA
    have hmul : f.orderAt z = d.orderAt z + q.orderAt z := by rw [hfq, orderAt_mul]
    rw [hd_eq z hzA] at hmul
    obtain ⟨nf, hnf⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hf z)
    obtain ⟨nq, hnq⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hq0 z)
    rw [← hnf, ← hnq] at hmul
    have : nf = nf + nq := WithTop.coe_injective (by exact_mod_cast hmul)
    have : nq = 0 := by omega
    simp [← hnq, this]
  refine ⟨d, q, hfq, hd0, hq0, ?_, ?_, hd_eq, hq_not⟩
  · ext z
    rw [mem_zeroSet_iff, ← orderAt_pos_iff]
    by_cases hzA : z ∈ A
    · simp [hzA, hd_eq z hzA, orderAt_pos_iff, ← mem_zeroSet_iff, hA hzA]
    · simp [hzA, hd_not z hzA]
  · ext z
    rw [mem_zeroSet_iff, ← orderAt_pos_iff, Set.mem_sdiff, mem_zeroSet_iff, ← orderAt_pos_iff]
    by_cases hzA : z ∈ A
    · simp [hzA, hq_in z hzA]
    · simp [hzA, hq_not z hzA]

/-- Every linear polynomial $z - a$ is irreducible in `Complex.EntireFunction`. -/
theorem irreducible_coord_sub (a : ℂ) : Irreducible (coord - const a) := by
  refine ⟨by rw [isUnit_iff, not_forall]; exact ⟨a, by simp⟩, fun p q hpq ↦ ?_⟩
  have hord_a : p.orderAt a + q.orderAt a = 1 := by
    rw [← orderAt_mul, ← hpq, orderAt_coord_sub_self]
  have hord_ne : ∀ z : ℂ, z ≠ a → p.orderAt z + q.orderAt z = 0 := fun z hza ↦ by
    rw [← orderAt_mul, ← hpq, orderAt_coord_sub_of_ne hza]
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hpq
    have := congrArg (fun g : EntireFunction ↦ g (a + 1)) hpq
    simp at this
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hpq
    have := congrArg (fun g : EntireFunction ↦ g (a + 1)) hpq
    simp at this
  obtain ⟨np, hnp⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hp0 a)
  obtain ⟨nq, hnq⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hq0 a)
  have hnp_add : np + nq = 1 := WithTop.coe_injective (by
    have h1 := hord_a
    rw [← hnp, ← hnq] at h1
    exact_mod_cast h1)
  rcases (by omega : np = 0 ∨ nq = 0) with h0 | h0
  · left
    rw [isUnit_iff]
    intro z
    rw [← orderAt_eq_zero_iff]
    rcases eq_or_ne z a with rfl | hza
    · simp [← hnp, h0]
    · exact (add_eq_zero.mp (hord_ne z hza)).1
  · right
    rw [isUnit_iff]
    intro z
    rw [← orderAt_eq_zero_iff]
    rcases eq_or_ne z a with rfl | hza
    · simp [← hnq, h0]
    · exact (add_eq_zero.mp (hord_ne z hza)).2

/-- An entire function is irreducible if and only if it is associated to a linear polynomial
$z - a$ for some $a \in \mathbb{C}$. -/
theorem irreducible_iff_associated_coord_sub {f : EntireFunction} :
    Irreducible f ↔ ∃ a : ℂ, Associated f (coord - const a) := by
  constructor
  · intro hf_irr
    have hnu : ¬ IsUnit f := hf_irr.not_isUnit
    rw [isUnit_iff, not_forall] at hnu
    obtain ⟨a, hfa⟩ := hnu
    rw [not_not] at hfa
    obtain ⟨q, hfq⟩ := exists_eq_sub_mul_of_apply_eq_zero hfa
    have hlin_nu : ¬ IsUnit (coord - const a) := (irreducible_coord_sub a).not_isUnit
    rcases hf_irr.isUnit_or_isUnit hfq with hlin_u | hq_u
    · exact False.elim (hlin_nu hlin_u)
    · obtain ⟨u, hu⟩ := hq_u
      exact ⟨a, ⟨u⁻¹, by rw [hfq, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩⟩
  · rintro ⟨a, u, hfu⟩
    exact (Associated.irreducible_iff ⟨u, hfu⟩).mpr (irreducible_coord_sub a)

/-- An entire function is irreducible if and only if it has a unique zero $a \in \mathbb{C}$, of
multiplicity $1$. -/
theorem irreducible_iff_zeroSet_eq_singleton {f : EntireFunction} :
    Irreducible f ↔ ∃ a : ℂ, f.zeroSet = {a} ∧ f.orderAt a = 1 := by
  rw [irreducible_iff_associated_coord_sub]
  constructor
  · rintro ⟨a, u, hfu⟩
    refine ⟨a, ?_, ?_⟩
    · ext z
      have hz_eq : (f * ↑u) z = 0 ↔ f z = 0 := by
        rw [mul_apply, mul_eq_zero, or_iff_left (isUnit_iff.mp u.isUnit z)]
      rw [mem_zeroSet_iff, ← hz_eq, hfu, sub_apply, coord_apply, const_apply, sub_eq_zero,
        mem_singleton_iff]
    · have hu_ord : (u : EntireFunction).orderAt a = 0 :=
        orderAt_eq_zero_iff.mpr (isUnit_iff.mp u.isUnit a)
      have hord_eq : f.orderAt a = (f * ↑u).orderAt a := by
        rw [orderAt_mul, hu_ord, add_zero]
      rw [hord_eq, hfu, orderAt_coord_sub_self]
  · rintro ⟨a, hzero, hord⟩
    have hf0 : f ≠ 0 := by
      intro h0
      have hsub := hzero ▸ (mem_zeroSet_iff.mpr (by rw [h0, zero_apply] : f (a + 1) = 0))
      rw [mem_singleton_iff] at hsub
      norm_num at hsub
    have hlin0 : coord - const a ≠ 0 := by
      intro h0
      have := congrArg (fun g : EntireFunction ↦ g (a + 1)) h0
      simp at this
    have hord_eq : ∀ z : ℂ, f.orderAt z = (coord - const a).orderAt z := fun z ↦ by
      rcases eq_or_ne z a with rfl | hza
      · rw [hord, orderAt_coord_sub_self]
      · have hfz : f z ≠ 0 := by
          intro h0
          exact hza (mem_singleton_iff.mp (hzero ▸ mem_zeroSet_iff.mpr h0))
        rw [orderAt_eq_zero_iff.mpr hfz, orderAt_coord_sub_of_ne hza]
    obtain ⟨u, hu, hfu⟩ := exists_mul_isUnit_of_orderAt_eq hf0 hlin0 hord_eq
    obtain ⟨u₀, rfl⟩ := hu
    refine ⟨a, u₀⁻¹, ?_⟩
    calc f * ↑u₀⁻¹ = (↑u₀ * (coord - const a)) * ↑u₀⁻¹ := by rw [hfu]
      _ = (coord - const a) * (↑u₀ * ↑u₀⁻¹) := by ring
      _ = coord - const a := by rw [Units.mul_inv, mul_one]

/-- In `Complex.EntireFunction`, an element is irreducible if and only if it is prime. -/
theorem irreducible_iff_prime {f : EntireFunction} : Irreducible f ↔ Prime f := by
  refine ⟨fun hf_irr ↦ ?_, Prime.irreducible⟩
  obtain ⟨a, hzero, hord⟩ := irreducible_iff_zeroSet_eq_singleton.mp hf_irr
  have hf0 : f ≠ 0 := by
    intro h0
    have := hzero ▸ mem_zeroSet_iff.mpr (by rw [h0, zero_apply] : f (a + 1) = 0)
    simp at this
  refine ⟨hf0, hf_irr.not_isUnit, fun p q hpq ↦ ?_⟩
  obtain ⟨r, hr⟩ := hpq
  have ha_zero : p a = 0 ∨ q a = 0 := by
    have ha_f : f a = 0 := (mem_zeroSet_iff).mp (hzero ▸ mem_singleton a)
    have hmul : p a * q a = 0 := by
      have := congrArg (fun g : EntireFunction ↦ g a) hr
      simpa [mul_apply, ha_f] using this.symm
    exact mul_eq_zero.mp hmul
  rcases ha_zero with hpa | hqa
  · left
    refine (dvd_iff_forall_orderAt_le hf0).mpr fun z ↦ ?_
    rcases eq_or_ne z a with rfl | hza
    · rw [hord]
      exact Order.one_le_iff_pos.mpr (orderAt_pos_iff.mpr hpa)
    · have hfz : f z ≠ 0 := fun h0 ↦ hza (mem_singleton_iff.mp (hzero ▸ mem_zeroSet_iff.mpr h0))
      rw [orderAt_eq_zero_iff.mpr hfz]
      exact bot_le
  · right
    refine (dvd_iff_forall_orderAt_le hf0).mpr fun z ↦ ?_
    rcases eq_or_ne z a with rfl | hza
    · rw [hord]
      exact Order.one_le_iff_pos.mpr (orderAt_pos_iff.mpr hqa)
    · have hfz : f z ≠ 0 := fun h0 ↦ hza (mem_singleton_iff.mp (hzero ▸ mem_zeroSet_iff.mpr h0))
      rw [orderAt_eq_zero_iff.mpr hfz]
      exact bot_le

end SubdivisorsAndIrreducibles

section NonNoetherianAndWitnesses

private lemma sinePi_ne_zero : sinePi ≠ 0 := by
  intro h0
  have hhalf : sinePi (1 / 2 : ℂ) = 0 := by rw [h0, zero_apply]
  obtain ⟨k, hk⟩ := sinePi_eq_zero_iff.mp hhalf
  have hre := congrArg Complex.re hk
  norm_num at hre
  have : (1 : ℝ) = 2 * (k : ℝ) := by linarith
  have hk_int : (1 : ℤ) = 2 * k := by exact_mod_cast this
  omega

/-- `Complex.EntireFunction` is not a Noetherian ring. -/
theorem not_isNoetherianRing : ¬ IsNoetherianRing EntireFunction := by
  intro hnoeth
  let tail : ℕ → Set ℂ := fun n ↦ {z : ℂ | ∃ k : ℕ, n ≤ k ∧ z = k}
  have htail_sub : ∀ n : ℕ, tail n ⊆ sinePi.zeroSet := by
    rintro n z ⟨k, _, rfl⟩
    exact mem_zeroSet_iff.mpr (sinePi_eq_zero_iff.mpr ⟨(k : ℤ), rfl⟩)
  have hg_ex : ∀ n : ℕ,
      ∃ g : EntireFunction, g ≠ 0 ∧ g.zeroSet = tail n ∧ ∀ z ∈ tail n, g.orderAt z = 1 := by
    intro n
    obtain ⟨hclosed, hdisc⟩ :=
      isClosed_and_isDiscrete_of_subset_zeroSet sinePi_ne_zero (htail_sub n)
    exact exists_zeroSet_eq hclosed hdisc
  choose g hg0 hg_zero hg_ord using hg_ex
  have hdvd : ∀ n : ℕ, g (n + 1) ∣ g n := by
    intro n
    refine (dvd_iff_forall_orderAt_le (hg0 (n + 1))).mpr fun z ↦ ?_
    by_cases hzn1 : z ∈ tail (n + 1)
    · obtain ⟨k, hk, rfl⟩ := hzn1
      have hzk : (k : ℂ) ∈ tail n := ⟨k, Nat.le_trans (Nat.le_succ n) hk, rfl⟩
      rw [hg_ord (n + 1) (k : ℂ) ⟨k, hk, rfl⟩, hg_ord n (k : ℂ) hzk]
    · have hz0 : g (n + 1) z ≠ 0 := fun h0 ↦ hzn1 (hg_zero (n + 1) ▸ mem_zeroSet_iff.mpr h0)
      rw [orderAt_eq_zero_iff.mpr hz0]
      exact bot_le
  let chain : ℕ →o Ideal EntireFunction :=
    { toFun := fun n ↦ Ideal.span {g n}
      monotone' := monotone_nat_of_le_succ fun n ↦
        Ideal.span_singleton_le_span_singleton.mpr (hdvd n) }
  rw [isNoetherianRing_iff, monotone_stabilizes_iff_noetherian.symm] at hnoeth
  obtain ⟨N, hN⟩ := hnoeth chain
  have heq : Ideal.span {g N} = Ideal.span {g (N + 1)} := hN (N + 1) (Nat.le_succ N)
  have hmem : g (N + 1) ∈ Ideal.span {g N} := heq ▸ Ideal.mem_span_singleton_self (g (N + 1))
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  have hgN_zero : g N (N : ℂ) = 0 :=
    (mem_zeroSet_iff).mp (hg_zero N ▸ ⟨N, le_rfl, rfl⟩)
  have hgN1_zero : g (N + 1) (N : ℂ) = 0 := by
    rw [hq, mul_apply, hgN_zero, zero_mul]
  have hmem1 : (N : ℂ) ∈ tail (N + 1) := hg_zero (N + 1) ▸ mem_zeroSet_iff.mpr hgN1_zero
  obtain ⟨k, hk, hkn⟩ := hmem1
  have hk_nat : N = k := by
    have := congrArg Complex.re hkn
    norm_num at this
    exact_mod_cast this
  omega

/-- `Complex.EntireFunction` is not a principal ideal ring. -/
theorem not_isPrincipalIdealRing : ¬ IsPrincipalIdealRing EntireFunction := fun _ ↦
  not_isNoetherianRing ((IsBezout.tfae (R := EntireFunction)).out 2 1 |>.mp ‹_›)

/-- `Complex.EntireFunction` is not a unique factorization domain. -/
theorem not_uniqueFactorizationMonoid : ¬ UniqueFactorizationMonoid EntireFunction := fun _ ↦
  not_isNoetherianRing ((IsBezout.tfae (R := EntireFunction)).out 3 1 |>.mp ‹_›)

/-- `Complex.EntireFunction` does not satisfy well-founded proper nonunit divisibility. -/
theorem not_wfDvdMonoid : ¬ WfDvdMonoid EntireFunction := fun _ ↦
  not_isNoetherianRing ((IsBezout.tfae (R := EntireFunction)).out 4 1 |>.mp ‹_›)

/-- Distinct linear factors $z - a$ and $z - b$ ($a \neq b$) are coprime in
`Complex.EntireFunction`. -/
theorem isCoprime_coord_sub {a b : ℂ} (hab : a ≠ b) :
    IsCoprime (coord - const a) (coord - const b) := by
  rw [isCoprime_iff_disjoint_zeroSet, Set.disjoint_left]
  intro z hza hzb
  rw [mem_zeroSet_iff, sub_apply, coord_apply, const_apply, sub_eq_zero] at hza hzb
  exact hab (hza.symm.trans hzb)

/-- `Complex.EntireFunction.sinePi` is a nonunit entire function. -/
theorem not_isUnit_sinePi : ¬ IsUnit sinePi := by
  rw [isUnit_iff, not_forall]
  exact ⟨0, by rw [not_not]; exact sinePi_eq_zero_iff.mpr ⟨0, by simp⟩⟩

end NonNoetherianAndWitnesses

end Complex.EntireFunction

