module

public import PaperLib.Analysis.Complex.RationalApproximation
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Meromorphic.PrincipalPart
import TauCeti.Analysis.Normed.Module.Exhaustion

/-!
# Mittag-Leffler's Theorem on Prescribed Principal Parts and Simple-Pole Residues

This module develops polynomial principal parts at isolated singularities and proves
Mittag-Leffler's global existence theorem on arbitrary open subsets $\Omega \subseteq \mathbb{C}$
via telescoping Runge domain-approximation corrections along filled compact exhaustions:

1. **Polynomial principal parts and global realization predicate**:
   `Complex.principalPartFun a Q` ($z \mapsto Q((z - a)^{-1})$), its membership in
   `Complex.rationalSubalgebraWithPoles {a}`, neighborhood analyticity away from $a$, global
   meromorphy, vanishing along `Filter.cocompact ℂ` when $Q.\mathrm{coeff}\ 0 = 0$, and the global
   realization predicate `Complex.RealizesPrincipalPartsOn Ω S Q f`.
2. **Closed-discrete singular sets via compact intersections**:
   `Complex.isClosed_preimage_and_isDiscrete_iff_forall_isCompact_inter_finite`, equating subspace
   closedness and discreteness of $S \subseteq \Omega$ with finiteness of $S \cap K$ on every
   compact $K \subseteq \Omega$, and automatic meromorphy
   `Complex.RealizesPrincipalPartsOn.meromorphicOn`.
3. **Mittag-Leffler's prescribed principal-part and prescribed residue theorems**:
   `Complex.exists_realizesPrincipalPartsOn` for arbitrary principal-part polynomials
   $Q : \mathbb{C} \to \mathbb{C}[X]$ at closed discrete singular sets $S \subseteq \Omega$,
   simple-pole residue realization `Complex.exists_meromorphicOn_simple_poles_with_residues` via
   `TauCeti.Contour.residue`, and positive and negative witnesses on
   $\mathbb{N} \subseteq \mathbb{C}$.

## Main declarations

* `Complex.principalPartFun`, `Complex.analyticOnNhd_principalPartFun`,
  `Complex.meromorphic_principalPartFun`, `Complex.tendsto_principalPartFun_cocompact`,
  `Complex.RealizesPrincipalPartsOn`: polynomial principal parts and global principal-part
  realizations on open planar sets.
* `Complex.isClosed_preimage_and_isDiscrete_iff_forall_isCompact_inter_finite`,
  `Complex.RealizesPrincipalPartsOn.meromorphicOn`: compact-intersection characterization of closed
  discrete singular sets and meromorphy of principal-part realizations.
* `Complex.exists_realizesPrincipalPartsOn`,
  `Complex.exists_meromorphicOn_simple_poles_with_residues`,
  `Complex.exists_meromorphicOn_natCast_simple_poles`,
  `Complex.not_realizesPrincipalPartsOn_zero_natCast_ones`: Mittag-Leffler's theorem, prescribed
  simple-pole residues, and infinite-pole positive/negative witnesses.
-/

public section

open Bornology Filter Function Metric Polynomial Set Topology

namespace Complex

section PrincipalPartDefs

/-- The principal-part function $z \mapsto Q((z - a)^{-1})$ centered at $a \in \mathbb{C}$
associated to a polynomial $Q \in \mathbb{C}[X]$. -/
noncomputable def principalPartFun (a : ℂ) (Q : ℂ[X]) (z : ℂ) : ℂ :=
  Q.eval (z - a)⁻¹

/-- Pointwise evaluation formula `principalPartFun a Q z = Q.eval (z - a)⁻¹`. -/
@[simp, grind =]
theorem principalPartFun_apply (a : ℂ) (Q : ℂ[X]) (z : ℂ) :
    principalPartFun a Q z = Q.eval (z - a)⁻¹ := by
  rw [principalPartFun]

/-- Definitional formula for `Complex.principalPartFun` as a function `ℂ → ℂ`. -/
theorem principalPartFun_def (a : ℂ) (Q : ℂ[X]) :
    principalPartFun a Q = fun z ↦ Q.eval (z - a)⁻¹ := by
  ext z
  exact principalPartFun_apply a Q z

/-- The principal-part function associated to the zero polynomial is identically zero. -/
@[simp]
theorem principalPartFun_zero (a : ℂ) :
    principalPartFun a 0 = 0 := by
  ext z
  simp [principalPartFun_apply]

/-- `Complex.principalPartFun a Q` belongs to `Complex.rationalSubalgebraWithPoles {a}`. -/
theorem principalPartFun_mem_rationalSubalgebraWithPoles (a : ℂ) (Q : ℂ[X]) :
    principalPartFun a Q ∈ rationalSubalgebraWithPoles {a} := by
  rw [principalPartFun_def]
  exact mem_rationalSubalgebraWithPoles_eval_inv_sub (mem_singleton a) Q

/-- `Complex.principalPartFun a Q` is complex-analytic on $\mathbb{C} \setminus \{a\}$. -/
theorem analyticOnNhd_principalPartFun (a : ℂ) (Q : ℂ[X]) :
    AnalyticOnNhd ℂ (principalPartFun a Q) {a}ᶜ :=
  analyticOnNhd_of_mem_rationalSubalgebraWithPoles
    (principalPartFun_mem_rationalSubalgebraWithPoles a Q)

/-- `Complex.principalPartFun a Q` is meromorphic everywhere on $\mathbb{C}$. -/
theorem meromorphic_principalPartFun (a : ℂ) (Q : ℂ[X]) :
    Meromorphic (principalPartFun a Q) := by
  intro z
  rcases eq_or_ne z a with rfl | hz
  · rw [principalPartFun_def]
    exact Polynomial.meromorphicAt_eval_inv_sub Q z
  · exact (analyticOnNhd_principalPartFun a Q z hz).meromorphicAt

/-- When $Q$ has zero constant term ($Q.\mathrm{coeff}\ 0 = 0$), `Complex.principalPartFun a Q`
tends to $0$ along `Filter.cocompact ℂ`. -/
theorem tendsto_principalPartFun_cocompact (a : ℂ) {Q : ℂ[X]} (hQ : Q.coeff 0 = 0) :
    Tendsto (principalPartFun a Q) (cocompact ℂ) (𝓝 0) := by
  have h0 : Q.eval 0 = 0 := by rwa [← coeff_zero_eq_eval_zero]
  have hinv : Tendsto (fun z : ℂ ↦ (z - a)⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded a)
  simpa [principalPartFun_def, Function.comp_def, h0] using
    (Q.continuous.tendsto 0).comp hinv

/-- A function $f : \mathbb{C} \to \mathbb{C}$ *realizes the principal-part datum* $Q$ at $S$ on
$\Omega$ if $f$ is complex differentiable on $\Omega \setminus S$ and near each $s \in S$ differs
from `Complex.principalPartFun s (Q s)` on a punctured neighborhood in $\Omega$ by a function
complex differentiable on that neighborhood. -/
def RealizesPrincipalPartsOn (Ω S : Set ℂ) (Q : ℂ → ℂ[X]) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Ω \ S) ∧
    ∀ s ∈ S, ∃ V : Set ℂ, IsOpen V ∧ s ∈ V ∧ V ⊆ Ω ∧
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h V ∧
        ∀ z ∈ V \ {s}, f z = principalPartFun s (Q s) z + h z

/-- Definitional characterization of `Complex.RealizesPrincipalPartsOn`. -/
@[simp, grind =]
theorem realizesPrincipalPartsOn_iff {Ω S : Set ℂ} {Q : ℂ → ℂ[X]} {f : ℂ → ℂ} :
    RealizesPrincipalPartsOn Ω S Q f ↔
      DifferentiableOn ℂ f (Ω \ S) ∧
        ∀ s ∈ S, ∃ V : Set ℂ, IsOpen V ∧ s ∈ V ∧ V ⊆ Ω ∧
          ∃ h : ℂ → ℂ, DifferentiableOn ℂ h V ∧
            ∀ z ∈ V \ {s}, f z = principalPartFun s (Q s) z + h z := by
  rw [RealizesPrincipalPartsOn]

end PrincipalPartDefs

/-! ### Mittag-Leffler's Theorem on Prescribed Principal Parts -/

section MittagLeffler

private lemma isOpen_sdiff_of_isClosed_preimage {Ω S : Set ℂ} (hΩ : IsOpen Ω)
    (hclosed : IsClosed (((↑) : Ω → ℂ) ⁻¹' S)) : IsOpen (Ω \ S) := by
  obtain ⟨U, hUo, hU_eq⟩ := isOpen_induced_iff.mp hclosed.isOpen_compl
  have hEq : Ω \ S = Ω ∩ U := by
    ext z
    by_cases hzΩ : z ∈ Ω
    · have h := Set.ext_iff.mp hU_eq ⟨z, hzΩ⟩
      simp only [mem_preimage, mem_compl_iff] at h
      simp [hzΩ, h]
    · simp [hzΩ]
  exact hEq ▸ hΩ.inter hUo

private lemma differentiableOn_sum_principalPartFun {F : Finset ℂ} {Q : ℂ → ℂ[X]} {U : Set ℂ}
    (hU : ∀ z ∈ U, z ∉ F) :
    DifferentiableOn ℂ (fun z ↦ ∑ s ∈ F, principalPartFun s (Q s) z) U :=
  DifferentiableOn.fun_sum fun s hs ↦
    ((analyticOnNhd_principalPartFun s (Q s)).mono fun z hzU hzs ↦
      hU z hzU (mem_singleton_iff.mp hzs ▸ hs)).differentiableOn

/-- A subset $S \subseteq \Omega$ of an open planar set $\Omega$ is closed in the subspace topology
of $\Omega$ and discrete if and only if $S \cap K$ is finite for every compact subset
$K \subseteq \Omega$. -/
theorem isClosed_preimage_and_isDiscrete_iff_forall_isCompact_inter_finite
    {Ω S : Set ℂ} (hΩ : IsOpen Ω) (hSΩ : S ⊆ Ω) :
    (IsClosed (((↑) : Ω → ℂ) ⁻¹' S) ∧ IsDiscrete S) ↔
      ∀ K ⊆ Ω, IsCompact K → (S ∩ K).Finite := by
  refine ⟨fun ⟨hclosed, hdisc⟩ K hKΩ hK ↦ ?_, fun hfin ↦ ?_⟩
  · have hO_closed : IsClosed (Ω \ S)ᶜ :=
      (isOpen_sdiff_of_isClosed_preimage hΩ hclosed).isClosed_compl
    have hSK : (Ω \ S)ᶜ ∩ K = S ∩ K := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff, not_and, not_not]
      exact ⟨fun ⟨h, hzK⟩ ↦ ⟨h (hKΩ hzK), hzK⟩, fun ⟨hzS, hzK⟩ ↦ ⟨fun _ ↦ hzS, hzK⟩⟩
    exact (hSK ▸ hK.inter_left hO_closed).finite (hdisc.mono inter_subset_left)
  · have hball : ∀ x ∈ Ω, ∃ r > 0, closedBall x r ⊆ Ω ∧ (S ∩ closedBall x r).Finite := by
      intro x hxΩ
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ x hxΩ
      have hsub : closedBall x (r / 2) ⊆ Ω :=
        (closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
      exact ⟨r / 2, half_pos hr_pos, hsub, hfin _ hsub (isCompact_closedBall x (r / 2))⟩
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff, isOpen_induced_iff]
      refine ⟨Ω \ S, isOpen_iff_forall_mem_open.mpr fun x ⟨hxΩ, hxS⟩ ↦ ?_,
        by ext ⟨z, hzΩ⟩; simp⟩
      obtain ⟨r, hr_pos, hsub, hfin_ball⟩ := hball x hxΩ
      exact ⟨ball x r \ (S ∩ closedBall x r),
        fun z ⟨hz_b, hz_n⟩ ↦ ⟨hsub (ball_subset_closedBall hz_b),
          fun hzS ↦ hz_n ⟨hzS, ball_subset_closedBall hz_b⟩⟩,
        isOpen_ball.sdiff hfin_ball.isClosed, ⟨mem_ball_self hr_pos, fun h ↦ hxS h.1⟩⟩
    · rw [isDiscrete_iff_forall_mem_exists_isOpen]
      intro y hyS
      obtain ⟨r, hr_pos, _, hfin_ball⟩ := hball y (hSΩ hyS)
      refine ⟨ball y r \ ((S ∩ closedBall y r) \ {y}),
        isOpen_ball.sdiff hfin_ball.sdiff.isClosed, ?_⟩
      ext z
      simp only [mem_inter_iff, Set.mem_sdiff, mem_singleton_iff]
      refine ⟨fun ⟨⟨hz_b, hz_n⟩, hzS⟩ ↦ by_contra fun hzy ↦
        hz_n ⟨⟨hzS, ball_subset_closedBall hz_b⟩, hzy⟩, ?_⟩
      rintro rfl
      exact ⟨⟨mem_ball_self hr_pos, fun h ↦ h.2 rfl⟩, hyS⟩

/-- Every function realizing principal parts at a subset $S \subseteq \Omega$ closed in $\Omega$ is
meromorphic on $\Omega$. -/
theorem RealizesPrincipalPartsOn.meromorphicOn {Ω S : Set ℂ} {Q : ℂ → ℂ[X]} {f : ℂ → ℂ}
    (hΩ : IsOpen Ω) (hclosed : IsClosed (((↑) : Ω → ℂ) ⁻¹' S))
    (hf : RealizesPrincipalPartsOn Ω S Q f) : MeromorphicOn f Ω := by
  intro z hzΩ
  by_cases hzS : z ∈ S
  · obtain ⟨V, hVo, hzV, _, h, hh_diff, hEq⟩ := hf.2 z hzS
    have hh_an : AnalyticAt ℂ h z := hh_diff.analyticAt (hVo.mem_nhds hzV)
    have hsum_mer : MeromorphicAt (fun w ↦ principalPartFun z (Q z) w + h w) z :=
      (meromorphic_principalPartFun z (Q z) z).add hh_an.meromorphicAt
    refine hsum_mer.congr ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hzV), self_mem_nhdsWithin]
      with w hwV hw_ne
    exact (hEq w ⟨hwV, hw_ne⟩).symm
  · exact (hf.1.analyticAt
      ((isOpen_sdiff_of_isClosed_preimage hΩ hclosed).mem_nhds ⟨hzΩ, hzS⟩)).meromorphicAt

/-- **Mittag-Leffler's theorem on prescribed principal parts**: let $\Omega \subseteq \mathbb{C}$ be
an open set, let $S \subseteq \Omega$ be closed in the subspace topology of $\Omega$ and discrete,
and let $Q : \mathbb{C} \to \mathbb{C}[X]$ assign a polynomial to each point (in particular with
$Q_s(0) = 0$). Then there exists $f : \mathbb{C} \to \mathbb{C}$ realizing the principal parts $Q$
at $S$ on $\Omega$ (`Complex.RealizesPrincipalPartsOn Ω S Q f`) and meromorphic on $\Omega$. -/
theorem exists_realizesPrincipalPartsOn {Ω S : Set ℂ} (hΩ : IsOpen Ω) (hSΩ : S ⊆ Ω)
    (hclosed : IsClosed (((↑) : Ω → ℂ) ⁻¹' S)) (hdisc : IsDiscrete S) (Q : ℂ → ℂ[X]) :
    ∃ f : ℂ → ℂ, RealizesPrincipalPartsOn Ω S Q f ∧ MeromorphicOn f Ω := by
  classical
  have hfin_inter :=
    (isClosed_preimage_and_isDiscrete_iff_forall_isCompact_inter_finite hΩ hSΩ).mp
      ⟨hclosed, hdisc⟩
  obtain ⟨K, hK_cpt, hK_sub_int, hK_union, hK_fill⟩ := hΩ.exists_isFilledIn_compact_exhaustion
  have hKΩ : ∀ n, K n ⊆ Ω := fun n z hz ↦ hK_union ▸ mem_iUnion.mpr ⟨n, hz⟩
  have hK_mono : ∀ n, K n ⊆ K (n + 1) := fun n ↦ (hK_sub_int n).trans interior_subset
  have hK_le : ∀ {m n}, m ≤ n → K m ⊆ K n := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | @step k _ ih => exact ih.trans (hK_mono k)
  let shellSet : ℕ → Set ℂ := fun n ↦
    Nat.casesOn n (S ∩ K 0) (fun m ↦ S ∩ (K (m + 1) \ K m))
  have hshell_fin : ∀ n, (shellSet n).Finite := by
    intro n
    cases n with
    | zero => exact hfin_inter (K 0) (hKΩ 0) (hK_cpt 0)
    | succ m =>
      exact (hfin_inter (K (m + 1)) (hKΩ (m + 1)) (hK_cpt (m + 1))).subset
        (inter_subset_inter_right S sdiff_subset)
  let finSK : ∀ m : ℕ, (S ∩ K m).Finite := fun m ↦ hfin_inter (K m) (hKΩ m) (hK_cpt m)
  let polesIn : ℕ → Finset ℂ := fun m ↦ (finSK m).toFinset
  have hmem_polesIn : ∀ (m : ℕ) (z : ℂ), z ∈ polesIn m ↔ z ∈ S ∩ K m :=
    fun m z ↦ (finSK m).mem_toFinset
  let shell : ℕ → Finset ℂ := fun n ↦ (hshell_fin n).toFinset
  have hmem_shell : ∀ (n : ℕ) (z : ℂ), z ∈ shell n ↔ z ∈ shellSet n :=
    fun n z ↦ (hshell_fin n).mem_toFinset
  let P : ℕ → ℂ → ℂ := fun n z ↦ ∑ s ∈ shell n, principalPartFun s (Q s) z
  have hcorr : ∀ m : ℕ, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g Ω ∧
      ∀ z ∈ K m, ‖P (m + 1) z - g z‖ < (2⁻¹ : ℝ) ^ (m + 1) := by
    intro m
    let U : Set ℂ := ((shell (m + 1) : Set ℂ))ᶜ
    have hU_open : IsOpen U := (shell (m + 1)).finite_toSet.isClosed.isOpen_compl
    have hKm_U : K m ⊆ U := by
      intro z hzKm hz_sh
      have hz_mem : z ∈ shell (m + 1) := Finset.mem_coe.mp hz_sh
      have hz_set := (hmem_shell (m + 1) z).mp hz_mem
      exact hz_set.2.2 hzKm
    have hP_diff : DifferentiableOn ℂ (P (m + 1)) U :=
      differentiableOn_sum_principalPartFun fun _ hzU ↦ hzU
    have htol : (0 : ℝ) < (2⁻¹ : ℝ) ^ (m + 1) := by positivity
    obtain ⟨g, _, hg_diff, hg_lt⟩ :=
      runge_domain_approx hΩ (hK_cpt m) (hKΩ m) (hK_fill m) hU_open hKm_U hP_diff htol
    exact ⟨g, hg_diff, hg_lt⟩
  choose g_succ hg_succ_diff hg_succ_lt using hcorr
  let g : ℕ → ℂ → ℂ := fun n ↦ Nat.casesOn n 0 (fun m ↦ g_succ m)
  have hg_diff : ∀ n, DifferentiableOn ℂ (g n) Ω := by
    intro n
    cases n with
    | zero => exact differentiableOn_const 0
    | succ m => exact hg_succ_diff m
  let term : ℕ → ℂ → ℂ := fun n z ↦ P n z - g n z
  let f : ℂ → ℂ := fun z ↦ ∑' n : ℕ, term n z
  have hshell_disj : Pairwise fun i j ↦ Disjoint (shell i) (shell j) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    refine Finset.disjoint_left.mpr fun s hsi hsj ↦ ?_
    have hsi' := (hmem_shell i s).mp hsi
    have hsj' := (hmem_shell j s).mp hsj
    cases j with
    | zero => omega
    | succ j' =>
      have hi_le : i ≤ j' := Nat.le_of_lt_succ hlt
      have hsKi : s ∈ K i := by
        cases i with
        | zero => exact hsi'.2
        | succ i' => exact hsi'.2.1
      exact hsj'.2.2 (hK_le hi_le hsKi)
  have hbiUnion_shell : ∀ m : ℕ,
      (Finset.range (m + 1)).biUnion shell = polesIn m := by
    intro m
    induction m with
    | zero =>
      ext s
      simp [shell, shellSet, polesIn]
    | succ m ih =>
      ext s
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.mem_union, ih,
        hmem_shell (m + 1) s, hmem_polesIn m s, hmem_polesIn (m + 1) s]
      dsimp [shellSet]
      refine ⟨?_, fun ⟨hsS, hsK1⟩ ↦ ?_⟩
      · rintro (⟨hsS, hsK1, _⟩ | ⟨hsS, hsKm⟩)
        · exact ⟨hsS, hsK1⟩
        · exact ⟨hsS, hK_mono m hsKm⟩
      · by_cases hsKm : s ∈ K m
        · exact Or.inr ⟨hsS, hsKm⟩
        · exact Or.inl ⟨hsS, hsK1, hsKm⟩
  have htail_diff : ∀ m : ℕ,
      DifferentiableOn ℂ (fun z ↦ ∑' k : ℕ, term (k + (m + 1)) z) (interior (K m)) ∧
        ∀ z ∈ K m, Summable fun k : ℕ ↦ term (k + (m + 1)) z := by
    intro m
    let u : ℕ → ℝ := fun k ↦ (2⁻¹ : ℝ) ^ (k + (m + 1))
    have hu_sum : Summable u := by
      have : u = fun k ↦ (2⁻¹ : ℝ) ^ (m + 1) * (2⁻¹ : ℝ) ^ k := by
        ext k; dsimp [u]; rw [add_comm, pow_add]
      rw [this]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hbound : ∀ (k : ℕ), ∀ z ∈ K m, ‖term (k + (m + 1)) z‖ ≤ u k := by
      intro k z hzKm
      have hz_le : z ∈ K (k + m) := hK_le (Nat.le_add_left m k) hzKm
      have hlt := hg_succ_lt (k + m) z hz_le
      have heq_idx : k + (m + 1) = (k + m) + 1 := by omega
      dsimp [term, g, u]
      rw [heq_idx]
      exact hlt.le
    have hunif : TendstoUniformlyOn
        (fun N z ↦ ∑ k ∈ Finset.range N, term (k + (m + 1)) z)
        (fun z ↦ ∑' k : ℕ, term (k + (m + 1)) z) atTop (interior (K m)) :=
      (tendstoUniformlyOn_tsum_nat hu_sum hbound).mono interior_subset
    have hpart_diff : ∀ k : ℕ, DifferentiableOn ℂ (term (k + (m + 1))) (interior (K m)) := by
      intro k
      refine DifferentiableOn.sub
        (differentiableOn_sum_principalPartFun fun z hz_int hz_sh ↦ ?_)
        ((hg_diff (k + (m + 1))).mono (interior_subset.trans (hKΩ m)))
      have hz_set := (hmem_shell (k + (m + 1)) z).mp hz_sh
      have heq_idx : k + (m + 1) = (k + m) + 1 := by omega
      rw [heq_idx] at hz_set
      exact hz_set.2.2 (hK_le (Nat.le_add_left m k) (interior_subset hz_int))
    refine ⟨hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun N ↦ DifferentiableOn.fun_sum fun k _ ↦ hpart_diff k)
      isOpen_interior, fun z hzKm ↦ .of_norm_bounded hu_sum fun k ↦ hbound k z hzKm⟩
  have hf_split : ∀ m : ℕ, ∀ z ∈ K m,
      f z = (∑ s ∈ polesIn m, principalPartFun s (Q s) z) -
        (∑ k ∈ Finset.range (m + 1), g k z) + ∑' k : ℕ, term (k + (m + 1)) z := by
    intro m z hzKm
    have hsum_tail : Summable fun k : ℕ ↦ term (k + (m + 1)) z := (htail_diff m).2 z hzKm
    have htsum_eq : f z = (∑ k ∈ Finset.range (m + 1), term k z) +
        ∑' k : ℕ, term (k + (m + 1)) z :=
      (Summable.sum_add_tsum_nat_add' (f := fun n ↦ term n z) (k := m + 1) hsum_tail).symm
    rw [htsum_eq]
    have hP_sum : ∑ k ∈ Finset.range (m + 1), P k z =
        ∑ s ∈ polesIn m, principalPartFun s (Q s) z := by
      rw [← hbiUnion_shell m, Finset.sum_biUnion]
      intro i _ j _ hij
      exact hshell_disj hij
    have hsub_sum : ∑ k ∈ Finset.range (m + 1), term k z =
        (∑ k ∈ Finset.range (m + 1), P k z) - ∑ k ∈ Finset.range (m + 1), g k z := by
      dsimp [term]
      exact Finset.sum_sub_distrib _ _
    rw [hsub_sum, hP_sum]
  have h_realizes : RealizesPrincipalPartsOn Ω S Q f := by
    refine ⟨?_, ?_⟩
    · intro z ⟨hzΩ, hzS⟩
      obtain ⟨m₀, hzm₀⟩ := mem_iUnion.mp (hK_union ▸ hzΩ)
      set m := m₀ + 1
      have hz_int : z ∈ interior (K m) := hK_sub_int m₀ hzm₀
      let F_m := polesIn m
      let V : Set ℂ := interior (K m) \ (F_m : Set ℂ)
      have hV_open : IsOpen V := isOpen_interior.sdiff F_m.finite_toSet.isClosed
      have hzV : z ∈ V := ⟨hz_int, fun hzF ↦ hzS (((hmem_polesIn m z).mp hzF).1)⟩
      have hdiff_rhs : DifferentiableOn ℂ
          (fun w ↦ (∑ s ∈ F_m, principalPartFun s (Q s) w) -
            (∑ k ∈ Finset.range (m + 1), g k w) + ∑' k : ℕ, term (k + (m + 1)) w) V :=
        ((differentiableOn_sum_principalPartFun (U := V) fun _ hwV ↦ hwV.2).sub
          (DifferentiableOn.fun_sum fun k _ ↦
            (hg_diff k).mono (sdiff_subset.trans (interior_subset.trans (hKΩ m))))).add
          ((htail_diff m).1.mono sdiff_subset)
      have hdiff_f : DifferentiableOn ℂ f V :=
        hdiff_rhs.congr fun w hwV ↦ hf_split m w (interior_subset hwV.1)
      exact (hdiff_f.differentiableAt (hV_open.mem_nhds hzV)).differentiableWithinAt
    · intro s₀ hs₀
      obtain ⟨m₀, hsm₀⟩ := mem_iUnion.mp (hK_union ▸ hSΩ hs₀)
      set m := m₀ + 1
      have hs_int : s₀ ∈ interior (K m) := hK_sub_int m₀ hsm₀
      let F_m := polesIn m
      have hsF : s₀ ∈ F_m := (hmem_polesIn m s₀).mpr ⟨hs₀, interior_subset hs_int⟩
      let V : Set ℂ := interior (K m) \ ((F_m.erase s₀ : Finset ℂ) : Set ℂ)
      have hV_open : IsOpen V := isOpen_interior.sdiff (F_m.erase s₀).finite_toSet.isClosed
      have hsV : s₀ ∈ V := ⟨hs_int, by simp⟩
      have hVΩ : V ⊆ Ω := sdiff_subset.trans (interior_subset.trans (hKΩ m))
      let h : ℂ → ℂ := fun w ↦
        (∑ s ∈ F_m.erase s₀, principalPartFun s (Q s) w) -
          (∑ k ∈ Finset.range (m + 1), g k w) + ∑' k : ℕ, term (k + (m + 1)) w
      have hh_diff : DifferentiableOn ℂ h V :=
        ((differentiableOn_sum_principalPartFun (U := V) fun _ hwV ↦ hwV.2).sub
          (DifferentiableOn.fun_sum fun k _ ↦ (hg_diff k).mono hVΩ)).add
          ((htail_diff m).1.mono sdiff_subset)
      refine ⟨V, hV_open, hsV, hVΩ, h, hh_diff, fun z ⟨hzV, _⟩ ↦ ?_⟩
      rw [hf_split m z (interior_subset hzV.1), ← Finset.add_sum_erase _ _ hsF]
      dsimp [h]
      ring
  exact ⟨f, h_realizes, h_realizes.meromorphicOn hΩ hclosed⟩

private lemma residue_eq_of_realizesPrincipalPartsOn_simple_pole {Ω S : Set ℂ} {Q : ℂ → ℂ[X]}
    {f : ℂ → ℂ} {s c : ℂ} (hreal : RealizesPrincipalPartsOn Ω S Q f) (hs : s ∈ S)
    (hQ : Q s = Polynomial.C c * Polynomial.X) :
    TauCeti.Contour.residue f s = c := by
  obtain ⟨V, hVo, hsV, _, h, hh_diff, hEq⟩ := hreal.2 s hs
  have hh_an : AnalyticAt ℂ h s := hh_diff.analyticAt (hVo.mem_nhds hsV)
  have hev : f =ᶠ[𝓝[≠] s] (fun z ↦ c * (z - s)⁻¹) + h := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hsV), self_mem_nhdsWithin]
      with z hzV hz_ne
    simpa [principalPartFun_apply, hQ] using hEq z ⟨hzV, hz_ne⟩
  have hdiff_pole : ∀ᶠ z in 𝓝[≠] s, DifferentiableAt ℂ (fun z : ℂ ↦ c * (z - s)⁻¹) z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ((differentiableAt_id.sub_const s).inv (sub_ne_zero.mpr hz)).const_mul c
  have hdiff_h : ∀ᶠ z in 𝓝[≠] s, DifferentiableAt ℂ h z := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hsV)] with z hzV
    exact hh_diff.differentiableAt (hVo.mem_nhds hzV)
  rw [TauCeti.Contour.residue_congr_nhdsNE hev,
    TauCeti.Contour.residue_add hdiff_pole hdiff_h,
    TauCeti.Contour.residue_const_mul_sub_inv,
    TauCeti.Contour.residue_eq_zero_of_analyticAt hh_an, add_zero]

/-- **Mittag-Leffler's theorem with prescribed simple-pole residues**: for any open set
$\Omega \subseteq \mathbb{C}$, any subset $S \subseteq \Omega$ closed in $\Omega$ and discrete, and
any residue assignment $r : \mathbb{C} \to \mathbb{C}$, there exists a meromorphic function $f$ on
$\Omega$, complex differentiable on $\Omega \setminus S$, realizing simple principal parts
$r(s) (z - s)^{-1}$ at every $s \in S$ and satisfying `TauCeti.Contour.residue f s = r s` for all
$s \in S$. -/
theorem exists_meromorphicOn_simple_poles_with_residues {Ω S : Set ℂ} (hΩ : IsOpen Ω)
    (hSΩ : S ⊆ Ω) (hclosed : IsClosed (((↑) : Ω → ℂ) ⁻¹' S)) (hdisc : IsDiscrete S)
    (r : ℂ → ℂ) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Ω \ S) ∧ MeromorphicOn f Ω ∧
      RealizesPrincipalPartsOn Ω S (fun s ↦ Polynomial.C (r s) * Polynomial.X) f ∧
      ∀ s ∈ S, TauCeti.Contour.residue f s = r s := by
  obtain ⟨f, hreal, hmer⟩ := exists_realizesPrincipalPartsOn hΩ hSΩ hclosed hdisc
    (fun s ↦ Polynomial.C (r s) * Polynomial.X)
  exact ⟨f, hreal.1, hmer, hreal, fun s hs ↦
    residue_eq_of_realizesPrincipalPartsOn_simple_pole hreal hs rfl⟩

/-! ### Non-Vacuity and Separation Witnesses -/

private lemma isClosed_preimage_and_isDiscrete_natCast :
    let S : Set ℂ := Set.range (fun n : ℕ ↦ (n : ℂ))
    IsClosed (((↑) : ↥(univ : Set ℂ) → ℂ) ⁻¹' S) ∧ IsDiscrete S := by
  intro S
  have hfin : ∀ K ⊆ (univ : Set ℂ), IsCompact K → (S ∩ K).Finite := by
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨N, hN⟩ := exists_nat_gt (max R 0)
    refine ((Finset.range N).image (fun n : ℕ ↦ (n : ℂ))).finite_toSet.subset ?_
    rintro z ⟨⟨n, rfl⟩, hzK⟩
    have hnorm : (n : ℝ) ≤ R := by
      simpa using mem_closedBall_zero_iff.mp (hR hzK)
    have hn_lt : n < N := by
      exact_mod_cast (hnorm.trans (le_max_left R 0)).trans_lt hN
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn_lt))
  exact (isClosed_preimage_and_isDiscrete_iff_forall_isCompact_inter_finite
    isOpen_univ (subset_univ S)).mpr hfin

/-- Positive Mittag-Leffler witness on $\mathbb{C}$: the infinite set $\mathbb{N} \subseteq
\mathbb{C}$ is closed and discrete in $\mathbb{C}$, and there exists a global meromorphic function
on $\mathbb{C}$, complex differentiable on $\mathbb{C} \setminus \mathbb{N}$, having residue $1$ at
every natural number $n \in \mathbb{N}$. -/
theorem exists_meromorphicOn_natCast_simple_poles :
    let S : Set ℂ := Set.range (fun n : ℕ ↦ (n : ℂ))
    IsClosed S ∧ IsDiscrete S ∧ S.Infinite ∧
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (univ \ S) ∧ MeromorphicOn f univ ∧
        ∀ n : ℕ, TauCeti.Contour.residue f (n : ℂ) = 1 := by
  intro S
  have hcd := isClosed_preimage_and_isDiscrete_natCast
  have hS_closed : IsClosed S := by
    simpa [Homeomorph.Set.univ] using
      (Homeomorph.Set.univ ℂ).isClosed_image.mpr hcd.1
  have hS_inf : S.Infinite := infinite_range_of_injective Nat.cast_injective
  obtain ⟨f, hf_diff, hf_mer, _, hf_res⟩ :=
    exists_meromorphicOn_simple_poles_with_residues isOpen_univ (subset_univ S) hcd.1 hcd.2
      (fun _ ↦ 1)
  exact ⟨hS_closed, hcd.2, hS_inf, f, hf_diff, hf_mer, fun n ↦ hf_res (n : ℂ) ⟨n, rfl⟩⟩

/-- Positive witness for `Complex.RealizesPrincipalPartsOn`: there exists a global function
realizing unit simple poles at $\mathbb{N} \subseteq \mathbb{C}$. -/
theorem exists_realizesPrincipalPartsOn_natCast_ones :
    ∃ f : ℂ → ℂ, RealizesPrincipalPartsOn univ (Set.range fun n : ℕ ↦ (n : ℂ))
      (fun _ ↦ Polynomial.X) f := by
  have hcd := isClosed_preimage_and_isDiscrete_natCast
  obtain ⟨f, hf_real, _⟩ := exists_realizesPrincipalPartsOn isOpen_univ
    (subset_univ (Set.range fun n : ℕ ↦ (n : ℂ))) hcd.1 hcd.2 (fun _ ↦ Polynomial.X)
  exact ⟨f, hf_real⟩

/-- Negative witness for `Complex.RealizesPrincipalPartsOn`: the identically zero function does not
realize unit simple poles at $\mathbb{N} \subseteq \mathbb{C}$. -/
theorem not_realizesPrincipalPartsOn_zero_natCast_ones :
    ¬ RealizesPrincipalPartsOn univ (Set.range fun n : ℕ ↦ (n : ℂ))
        (fun _ ↦ Polynomial.X) 0 := by
  intro hreal
  have hres := residue_eq_of_realizesPrincipalPartsOn_simple_pole hreal
    ⟨0, Nat.cast_zero⟩ (by simp : (Polynomial.X : ℂ[X]) = Polynomial.C 1 * Polynomial.X)
  rw [TauCeti.Contour.residue_eq_zero_of_analyticAt (f := (0 : ℂ → ℂ)) analyticAt_const] at hres
  exact zero_ne_one hres

end MittagLeffler

end Complex
