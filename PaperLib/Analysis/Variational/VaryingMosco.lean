module

public import PaperLib.Analysis.Variational.ClosedFormSemigroup
public import PaperLib.Analysis.Variational.VaryingHilbert
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Mosco Convergence of Quadratic Forms on Varying Real Hilbert Spaces

This module defines Mosco convergence of sequences of closed nonnegative symmetric quadratic forms
along Kuwae–Shioya converging sequences of real Hilbert spaces (`Variational.HilbertConvergence`),
introduces Kolesnikov's core-convergence datum (`Variational.KolesnikovConvergence`) and the induced
Hilbert-space convergence of the form spaces, proves the repaired Kolesnikov criterion for Mosco
convergence (`Variational.mosco_of_kolesnikov`), and constructs two explicit counterexamples on
`ℓ²(ℕ)` demonstrating sharpness of both the subsequence `H¹`-weak hypothesis and the need for
`H¹`-weakness even when `H = H¹` with uniformly equivalent norms, under standard Lean axioms.

## Main declarations

* `Variational.HilbertConvergence.TendstoMoscoForm`,
  `Variational.HilbertConvergence.tendstoMoscoForm_def`,
  `Variational.HilbertConvergence.tendstoMoscoForm_iff`,
  `Variational.HilbertConvergence.TendstoMoscoForm.subseq`,
  `Variational.HilbertConvergence.tendstoMoscoForm_iff_limsup_le`,
  `Variational.HilbertConvergence.ofLinearIsometry_tendstoWeak_iff`,
  `Variational.HilbertConvergence.ofLinearIsometry_tendstoMoscoForm_iff`: Mosco convergence of
  closed quadratic forms on varying Hilbert spaces, subsequence stability, `limsup` recovery
  characterization, and isometric specialization.
* `Variational.KolesnikovConvergence`,
  `Variational.KolesnikovConvergence.formSpaceHilbertConvergence`,
  `Variational.KolesnikovConvergence.TendstoStrong_formSpace_implies_H`,
  `Variational.KolesnikovConvergence.TendstoStrong_formSpace_tendsto_eval`: Kolesnikov's
  dense-form-core convergence datum, induced Hilbert convergence of form spaces `Q.FormSpace`,
  and compatibility of strong `H¹` convergence with `H`-strong convergence and form values.
* `Variational.mosco_of_kolesnikov`: Mosco convergence from `KolesnikovConvergence` together with
  `H¹`-weak precompactness along every strictly increasing subsequence of `H`-weakly convergent
  sequences with uniformly bounded form energies.
* `Variational.exists_fullSeq_kolesnikov_not_mosco`: explicit `ℓ²(ℕ)` counterexample satisfying
  both `KolesnikovConvergence` and the full-sequence `H¹`-weak hypothesis while failing Mosco
  convergence.
* `Variational.exists_kolesnikov_H_eq_H1_remark_counterexample`: explicit `ℓ²(ℕ)` counterexample
  with `D(ξ_n) = D(ξ) = ℓ²(ℕ)` and uniformly equivalent norms `‖u‖² ≤ ‖u‖² + ξ_n(u) ≤ 5 ‖u‖²`
  where `H`-weak convergence fails to imply `H¹`-weak convergence and Mosco I fails.

## References

* Mario Ayala, Nicolas Dirr, Grigorios A. Pavliotis, Johannes Zimmer, *Reversibility, covariance
  and coarse-graining for Langevin dynamics: On the choice of multiplicative noise*,
  arXiv:2511.03347 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

universe u v

namespace Variational

private theorem ereal_liminf_le_liminf_comp {f : ℕ → EReal} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    liminf f atTop ≤ liminf (fun k ↦ f (φ k)) atTop := by
  by_contra! hlt
  obtain ⟨b, hb₁, hb₂⟩ := exists_between hlt
  have hev : ∀ᶠ n in atTop, b < f n := eventually_lt_of_lt_liminf hb₂
  have hle : b ≤ liminf (fun k ↦ f (φ k)) atTop := by
    refine le_liminf_of_le (h := ?_)
    filter_upwards [hφ.eventually hev] with k hk
    exact hk.le
  exact hb₁.not_ge hle

private theorem exists_strictMono_subseq_of_frequently {P : ℕ → ℕ → Prop}
    (hP : ∀ k, ∃ᶠ n in atTop, P k n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P k (φ k) := by
  classical
  have hstep : ∀ k N : ℕ, ∃ n > N, P k n := fun k N ↦ by
    obtain ⟨n, hnN, hn⟩ := Filter.frequently_atTop.mp (hP k) (N + 1)
    exact ⟨n, Nat.lt_of_succ_le hnN, hn⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0))
    fun k prev ↦ Classical.choose (hstep (k + 1) prev)
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ (Classical.choose_spec (hstep (k + 1) (φ k))).1,
    ?_⟩
  rintro (_ | k)
  · exact (Classical.choose_spec (hstep 0 0)).2
  · exact (Classical.choose_spec (hstep (k + 1) (φ k))).2

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Mosco convergence of closed quadratic forms on varying Hilbert spaces -/

section TendstoMoscoForm

variable {H : Type u} {Hseq : ℕ → Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [∀ n, NormedAddCommGroup (Hseq n)] [∀ n, InnerProductSpace ℝ (Hseq n)]
  [∀ n, CompleteSpace (Hseq n)]

/-- Mosco convergence of closed quadratic forms `Qseq n` on `Hseq n` to `Q` on `H` along a
Kuwae–Shioya Hilbert convergence datum `C`:
1. (Mosco I) `Q.eval u₀ ≤ liminf_{n → ∞} (Qseq n).eval (u n)` whenever `u n ⇀ u₀` weakly along `C`;
2. (Mosco II) every `u₀ : H` admits a strongly convergent recovery sequence `u n → u₀` along `C`
   with `(Qseq n).eval (u n) → Q.eval u₀`. -/
def HilbertConvergence.TendstoMoscoForm (C : HilbertConvergence H Hseq)
    (Qseq : ∀ n, ClosedQuadraticForm (Hseq n)) (Q : ClosedQuadraticForm H) : Prop :=
  (∀ (u : ∀ n, Hseq n) (u₀ : H), C.TendstoWeak u u₀ →
    Q.eval u₀ ≤ liminf (fun n ↦ (Qseq n).eval (u n)) atTop) ∧
  ∀ (u₀ : H), ∃ u : ∀ n, Hseq n,
    C.TendstoStrong u u₀ ∧ Tendsto (fun n ↦ (Qseq n).eval (u n)) atTop (𝓝 (Q.eval u₀))

/-- Definitional characterization of `HilbertConvergence.TendstoMoscoForm`. -/
theorem HilbertConvergence.tendstoMoscoForm_def (C : HilbertConvergence H Hseq)
    (Qseq : ∀ n, ClosedQuadraticForm (Hseq n)) (Q : ClosedQuadraticForm H) :
    C.TendstoMoscoForm Qseq Q ↔
      (∀ (u : ∀ n, Hseq n) (u₀ : H), C.TendstoWeak u u₀ →
        Q.eval u₀ ≤ liminf (fun n ↦ (Qseq n).eval (u n)) atTop) ∧
      ∀ (u₀ : H), ∃ u : ∀ n, Hseq n,
        C.TendstoStrong u u₀ ∧ Tendsto (fun n ↦ (Qseq n).eval (u n)) atTop (𝓝 (Q.eval u₀)) :=
  Iff.rfl

/-- Characterization of `HilbertConvergence.TendstoMoscoForm` with implicit arguments. -/
theorem HilbertConvergence.tendstoMoscoForm_iff {C : HilbertConvergence H Hseq}
    {Qseq : ∀ n, ClosedQuadraticForm (Hseq n)} {Q : ClosedQuadraticForm H} :
    C.TendstoMoscoForm Qseq Q ↔
      (∀ (u : ∀ n, Hseq n) (u₀ : H), C.TendstoWeak u u₀ →
        Q.eval u₀ ≤ liminf (fun n ↦ (Qseq n).eval (u n)) atTop) ∧
      ∀ (u₀ : H), ∃ u : ∀ n, Hseq n,
        C.TendstoStrong u u₀ ∧ Tendsto (fun n ↦ (Qseq n).eval (u n)) atTop (𝓝 (Q.eval u₀)) :=
  Iff.rfl

/-- Equivalent `limsup` formulation of Mosco II in the presence of Mosco I. -/
theorem HilbertConvergence.tendstoMoscoForm_iff_limsup_le (C : HilbertConvergence H Hseq)
    (Qseq : ∀ n, ClosedQuadraticForm (Hseq n)) (Q : ClosedQuadraticForm H) :
    C.TendstoMoscoForm Qseq Q ↔
      (∀ (u : ∀ n, Hseq n) (u₀ : H), C.TendstoWeak u u₀ →
        Q.eval u₀ ≤ liminf (fun n ↦ (Qseq n).eval (u n)) atTop) ∧
      ∀ (u₀ : H), ∃ u : ∀ n, Hseq n,
        C.TendstoStrong u u₀ ∧ limsup (fun n ↦ (Qseq n).eval (u n)) atTop ≤ Q.eval u₀ := by
  rw [HilbertConvergence.tendstoMoscoForm_def]
  refine and_congr_right fun hI ↦ ⟨fun hII u₀ ↦ ?_, fun hII u₀ ↦ ?_⟩
  · obtain ⟨u, hu, heval⟩ := hII u₀
    exact ⟨u, hu, heval.limsup_eq.le⟩
  · obtain ⟨u, hu, hsup⟩ := hII u₀
    exact ⟨u, hu, tendsto_of_le_liminf_of_limsup_le (hI u u₀ hu.tendstoWeak) hsup⟩

/-- Mosco convergence of quadratic forms passes to every strictly increasing subsequence. -/
theorem HilbertConvergence.TendstoMoscoForm.subseq
    {C : HilbertConvergence H Hseq} {Qseq : ∀ n, ClosedQuadraticForm (Hseq n)}
    {Q : ClosedQuadraticForm H} (hM : C.TendstoMoscoForm Qseq Q)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    (C.subseq hφ).TendstoMoscoForm (fun k ↦ Qseq (φ k)) Q := by
  classical
  rw [HilbertConvergence.tendstoMoscoForm_def] at hM ⊢
  refine ⟨fun u u₀ hu ↦ ?_, fun u₀ ↦ ?_⟩
  · obtain ⟨w, hw⟩ := C.exists_tendstoStrong u₀
    let utilde : ∀ n, Hseq n := fun n ↦
      if h : ∃ k, φ k = n then h.choose_spec ▸ u h.choose else w n
    have hrec_eq : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (hp : φ k₁ = φ k₂), hp ▸ u k₁ = u k₂ := by
      rintro k₁ _ rfl _; rfl
    have hrec_norm : ∀ {k n : ℕ} (hp : φ k = n), ‖hp ▸ u k‖ = ‖u k‖ := by
      rintro k _ rfl; rfl
    have hutilde_apply : ∀ k, utilde (φ k) = u k := fun k ↦ by
      dsimp only [utilde]
      split_ifs with hex
      · exact hrec_eq (hφ.injective hex.choose_spec) hex.choose_spec
      · exact absurd ⟨k, rfl⟩ hex
    have hutilde_weak : C.TendstoWeak utilde u₀ := by
      rw [C.tendstoWeak_iff_bounded_and_embed]
      obtain ⟨M₁, -, hM₁⟩ := hu.bddAbove_norm
      obtain ⟨M₂, -, hM₂⟩ := hw.bddAbove_norm
      refine ⟨⟨max M₁ M₂, fun n ↦ ?_⟩, fun v ↦ ?_⟩
      · dsimp only [utilde]
        split_ifs with hex
        · rw [hrec_norm hex.choose_spec]
          exact (hM₁ _).trans (le_max_left M₁ M₂)
        · exact (hM₂ n).trans (le_max_right M₁ M₂)
      · rw [Metric.tendsto_nhds]
        intro ε hε
        have hu_ev :=
          (hu.tendsto_inner_embed v).eventually (Metric.ball_mem_nhds ⟪u₀, (v : H)⟫_ℝ hε)
        have hw_ev :=
          (hw.tendstoWeak.tendsto_inner_embed v).eventually
            (Metric.ball_mem_nhds ⟪u₀, (v : H)⟫_ℝ hε)
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hu_ev
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hw_ev
        refine Filter.eventually_atTop.mpr ⟨max (φ K) N, fun n hn ↦ ?_⟩
        by_cases hex : ∃ k, φ k = n
        · obtain ⟨k, rfl⟩ := hex
          have hKk : K ≤ k := hφ.le_iff_le.mp ((le_max_left _ _).trans hn)
          simpa only [hutilde_apply k, HilbertConvergence.subseq_embed_apply] using hK k hKk
        · have hnN : N ≤ n := (le_max_right _ _).trans hn
          have hdef : utilde n = w n := by dsimp only [utilde]; simp only [hex, ↓reduceDIte]
          rw [hdef]
          exact hN n hnN
    have hle1 : Q.eval u₀ ≤ liminf (fun n ↦ (Qseq n).eval (utilde n)) atTop :=
      hM.1 utilde u₀ hutilde_weak
    have hle2 : liminf (fun n ↦ (Qseq n).eval (utilde n)) atTop ≤
        liminf (fun k ↦ (Qseq (φ k)).eval (u k)) atTop := by
      have hcomp := ereal_liminf_le_liminf_comp (f := fun n ↦ (Qseq n).eval (utilde n))
        hφ.tendsto_atTop
      simpa only [hutilde_apply] using hcomp
    exact hle1.trans hle2
  · obtain ⟨u, hu, heval⟩ := hM.2 u₀
    exact ⟨fun k ↦ u (φ k), hu.subseq hφ, heval.comp hφ.tendsto_atTop⟩

/-- For linear isometries `Φ n : H →ₗᵢ[ℝ] Hseq n`, weak convergence `u ⇀ u₀` is equivalent to
uniform norm boundedness together with `⟪u n, Φ n v⟫ → ⟪u₀, v⟫` for every `v : H`. -/
theorem HilbertConvergence.ofLinearIsometry_tendstoWeak_iff
    (Φ : ∀ n : ℕ, H →ₗᵢ[ℝ] Hseq n) (u : ∀ n, Hseq n) (u₀ : H) :
    (HilbertConvergence.ofLinearIsometry Φ).TendstoWeak u u₀ ↔
      (∃ M : ℝ, ∀ n, ‖u n‖ ≤ M) ∧
      ∀ v : H, Tendsto (fun n ↦ ⟪u n, Φ n v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ) := by
  rw [HilbertConvergence.tendstoWeak_iff_bounded_and_embed]
  refine and_congr_right fun _ ↦ ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · simpa only [HilbertConvergence.ofLinearIsometry_embed_apply] using h ⟨v, trivial⟩
  · simpa only [HilbertConvergence.ofLinearIsometry_embed_apply] using h (v : H)

/-- Specialization of `TendstoMoscoForm` to `HilbertConvergence.ofLinearIsometry Φ`. -/
@[simp, grind =]
theorem HilbertConvergence.ofLinearIsometry_tendstoMoscoForm_iff
    (Φ : ∀ n : ℕ, H →ₗᵢ[ℝ] Hseq n)
    (Qseq : ∀ n, ClosedQuadraticForm (Hseq n)) (Q : ClosedQuadraticForm H) :
    (HilbertConvergence.ofLinearIsometry Φ).TendstoMoscoForm Qseq Q ↔
      (∀ (u : ∀ n, Hseq n) (u₀ : H),
        (∃ M : ℝ, ∀ n, ‖u n‖ ≤ M) →
        (∀ v : H, Tendsto (fun n ↦ ⟪u n, Φ n v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ)) →
        Q.eval u₀ ≤ liminf (fun n ↦ (Qseq n).eval (u n)) atTop) ∧
      ∀ (u₀ : H), ∃ u : ∀ n, Hseq n,
        Tendsto (fun n ↦ ‖u n - Φ n u₀‖) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (Qseq n).eval (u n)) atTop (𝓝 (Q.eval u₀)) := by
  rw [HilbertConvergence.tendstoMoscoForm_def]
  refine and_congr ?_ ?_
  · constructor
    · intro h u u₀ hbdd hinner
      exact h u u₀ ((HilbertConvergence.ofLinearIsometry_tendstoWeak_iff Φ u u₀).mpr
        ⟨hbdd, hinner⟩)
    · intro h u u₀ hu
      obtain ⟨hbdd, hinner⟩ :=
        (HilbertConvergence.ofLinearIsometry_tendstoWeak_iff Φ u u₀).mp hu
      exact h u u₀ hbdd hinner
  · refine forall_congr' fun u₀ ↦ exists_congr fun u ↦ and_congr_left fun _ ↦ ?_
    exact HilbertConvergence.ofLinearIsometry_tendstoStrong_iff Φ u u₀

end TendstoMoscoForm

/-! ### Kolesnikov convergence and induced form Hilbert spaces -/

section KolesnikovConvergence

/-- Kolesnikov convergence data for closed quadratic forms `Qseq n` on `Hseq n` and `Q` on `H`
along `C : HilbertConvergence H Hseq`: a dense linear subspace `formCore` of `Q.FormSpace`
contained in `C.core` whose embedded images lie in `(Qseq n).domain` and satisfy
`(Qseq n).eval (C.embed n v) → Q.eval v`. -/
structure KolesnikovConvergence {H : Type u} {Hseq : ℕ → Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [∀ n, NormedAddCommGroup (Hseq n)] [∀ n, InnerProductSpace ℝ (Hseq n)]
    [∀ n, CompleteSpace (Hseq n)]
    (C : HilbertConvergence H Hseq)
    (Qseq : ∀ n, ClosedQuadraticForm (Hseq n))
    (Q : ClosedQuadraticForm H) where
  /-- Dense linear subspace of `Q.FormSpace`. -/
  formCore : Submodule ℝ Q.FormSpace
  /-- Density of `formCore` in `Q.FormSpace`. -/
  dense_formCore : Dense (formCore : Set Q.FormSpace)
  /-- Every vector in `formCore` projects into `C.core`. -/
  core_mem : ∀ v : formCore, ((v : Q.FormSpace) : H) ∈ C.core
  /-- Embedded `formCore` elements lie in `(Qseq n).domain`. -/
  embed_mem_domain : ∀ (n : ℕ) (v : formCore),
    C.embed n ⟨((v : Q.FormSpace) : H), core_mem v⟩ ∈ (Qseq n).domain
  /-- Convergence of form values on `formCore`. -/
  tendsto_eval : ∀ v : formCore,
    Tendsto
      (fun n ↦ (Qseq n).eval (C.embed n ⟨((v : Q.FormSpace) : H), core_mem v⟩))
      atTop (𝓝 (Q.eval ((v : Q.FormSpace) : H)))

section KolesnikovAPI

variable {H : Type u} {Hseq : ℕ → Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [∀ n, NormedAddCommGroup (Hseq n)] [∀ n, InnerProductSpace ℝ (Hseq n)]
  [∀ n, CompleteSpace (Hseq n)]
  {C : HilbertConvergence H Hseq}
  {Qseq : ∀ n, ClosedQuadraticForm (Hseq n)}
  {Q : ClosedQuadraticForm H}

/-- Restriction of a `KolesnikovConvergence` datum to a strictly increasing subsequence. -/
@[expose]
def KolesnikovConvergence.subseq (K : KolesnikovConvergence C Qseq Q)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    KolesnikovConvergence (C.subseq hφ) (fun k ↦ Qseq (φ k)) Q where
  formCore := K.formCore
  dense_formCore := K.dense_formCore
  core_mem := K.core_mem
  embed_mem_domain k v := K.embed_mem_domain (φ k) v
  tendsto_eval v := (K.tendsto_eval v).comp hφ.tendsto_atTop

/-- Induced Kuwae–Shioya convergence of the form Hilbert spaces `(Qseq n).FormSpace` to
`Q.FormSpace` equipped with graph norms `‖u‖² + Q.eval u`. -/
@[expose]
noncomputable def KolesnikovConvergence.formSpaceHilbertConvergence
    (K : KolesnikovConvergence C Qseq Q) :
    HilbertConvergence Q.FormSpace (fun n ↦ (Qseq n).FormSpace) where
  core := K.formCore
  dense_core := K.dense_formCore
  embed n :=
    { toFun := fun v ↦
        ⟨⟨C.embed n ⟨((v : Q.FormSpace) : H), K.core_mem v⟩, K.embed_mem_domain n v⟩⟩
      map_add' := fun u w ↦ ClosedQuadraticForm.FormSpace.ext <| by
        change C.embed n ⟨(((u + w : K.formCore) : Q.FormSpace) : H), K.core_mem (u + w)⟩ =
          C.embed n ⟨((u : Q.FormSpace) : H), K.core_mem u⟩ +
          C.embed n ⟨((w : Q.FormSpace) : H), K.core_mem w⟩
        rw [← map_add]
        exact congrArg (C.embed n) (Subtype.ext rfl)
      map_smul' := fun c u ↦ ClosedQuadraticForm.FormSpace.ext <| by
        change C.embed n ⟨(((c • u : K.formCore) : Q.FormSpace) : H), K.core_mem (c • u)⟩ =
          c • C.embed n ⟨((u : Q.FormSpace) : H), K.core_mem u⟩
        rw [← map_smul]
        exact congrArg (C.embed n) (Subtype.ext rfl) }
  tendsto_norm_embed v := by
    let vC : C.core := ⟨((v : Q.FormSpace) : H), K.core_mem v⟩
    change Tendsto
      (fun n ↦ ‖(⟨⟨C.embed n vC, K.embed_mem_domain n v⟩⟩ : (Qseq n).FormSpace)‖)
      atTop (𝓝 ‖(v : Q.FormSpace)‖)
    have hH : Tendsto (fun n ↦ ‖C.embed n vC‖ ^ 2) atTop (𝓝 (‖(vC : H)‖ ^ 2)) :=
      (C.tendsto_norm_embed vC).pow 2
    have hQ_ereal :
        Tendsto (fun n ↦
          (((Qseq n).bilinear ⟨C.embed n vC, K.embed_mem_domain n v⟩
            ⟨C.embed n vC, K.embed_mem_domain n v⟩ : ℝ) : EReal))
          atTop (𝓝 ((Q.bilinear (v : Q.FormSpace).val (v : Q.FormSpace).val : ℝ) : EReal)) := by
      have h := K.tendsto_eval v
      have hL : (fun n ↦ (Qseq n).eval (C.embed n vC)) =
          fun n ↦ (((Qseq n).bilinear ⟨C.embed n vC, K.embed_mem_domain n v⟩
            ⟨C.embed n vC, K.embed_mem_domain n v⟩ : ℝ) : EReal) := by
        ext n; exact (Qseq n).eval_of_mem (K.embed_mem_domain n v)
      have hR : Q.eval ((v : Q.FormSpace) : H) =
          ((Q.bilinear (v : Q.FormSpace).val (v : Q.FormSpace).val : ℝ) : EReal) :=
        Q.eval_coe_formSpace (v : Q.FormSpace)
      rwa [hL, hR] at h
    have hQ : Tendsto (fun n ↦
        (Qseq n).bilinear ⟨C.embed n vC, K.embed_mem_domain n v⟩
          ⟨C.embed n vC, K.embed_mem_domain n v⟩)
        atTop (𝓝 (Q.bilinear (v : Q.FormSpace).val (v : Q.FormSpace).val)) :=
      EReal.tendsto_coe.mp hQ_ereal
    have hnorm_n : ∀ n,
        ‖(⟨⟨C.embed n vC, K.embed_mem_domain n v⟩⟩ : (Qseq n).FormSpace)‖ ^ 2 =
          ‖C.embed n vC‖ ^ 2 +
          (Qseq n).bilinear ⟨C.embed n vC, K.embed_mem_domain n v⟩
            ⟨C.embed n vC, K.embed_mem_domain n v⟩ := fun n ↦ by
      simpa only [ClosedQuadraticForm.FormSpace.coe_mk] using
        ClosedQuadraticForm.FormSpace.norm_sq_eq
          (⟨⟨C.embed n vC, K.embed_mem_domain n v⟩⟩ : (Qseq n).FormSpace)
    have hnorm_v : ‖(v : Q.FormSpace)‖ ^ 2 =
        ‖(vC : H)‖ ^ 2 + Q.bilinear (v : Q.FormSpace).val (v : Q.FormSpace).val :=
      ClosedQuadraticForm.FormSpace.norm_sq_eq _
    have hsq : Tendsto (fun n ↦
        ‖(⟨⟨C.embed n vC, K.embed_mem_domain n v⟩⟩ : (Qseq n).FormSpace)‖ ^ 2)
        atTop (𝓝 (‖(v : Q.FormSpace)‖ ^ 2)) := by
      simp_rw [hnorm_n, hnorm_v]
      exact hH.add hQ
    have hsqrt := (Real.continuous_sqrt.tendsto _).comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

theorem KolesnikovConvergence.formSpaceHilbertConvergence_core
    (K : KolesnikovConvergence C Qseq Q) :
    K.formSpaceHilbertConvergence.core = K.formCore :=
  rfl

@[simp]
theorem KolesnikovConvergence.formSpaceHilbertConvergence_embed_apply
    (K : KolesnikovConvergence C Qseq Q) (n : ℕ) (v : K.formCore) :
    K.formSpaceHilbertConvergence.embed n v =
      ⟨⟨C.embed n ⟨((v : Q.FormSpace) : H), K.core_mem v⟩, K.embed_mem_domain n v⟩⟩ :=
  rfl

/-- Strong convergence in the form Hilbert spaces `(Qseq n).FormSpace` implies strong convergence
in the ambient Hilbert spaces `Hseq n`. -/
theorem KolesnikovConvergence.TendstoStrong_formSpace_implies_H
    (K : KolesnikovConvergence C Qseq Q)
    {u : ∀ n, (Qseq n).FormSpace} {u₀ : Q.FormSpace}
    (hu : K.formSpaceHilbertConvergence.TendstoStrong u u₀) :
    C.TendstoStrong (fun n ↦ (u n : Hseq n)) (u₀ : H) := by
  rw [HilbertConvergence.tendstoStrong_iff_eventually] at hu ⊢
  obtain ⟨v, hv, hev⟩ := hu
  refine ⟨fun M ↦ ⟨((v M : Q.FormSpace) : H), K.core_mem (v M)⟩, ?_, fun ε hε ↦ ?_⟩
  · have hinc := (ClosedQuadraticForm.FormSpace.inclusion Q).continuous.continuousAt.tendsto.comp hv
    simpa only [Function.comp_def, ClosedQuadraticForm.FormSpace.inclusion_apply] using hinc
  · filter_upwards [hev ε hε] with M hM
    filter_upwards [hM] with n hn
    have heq :
        C.embed n ⟨((v M : Q.FormSpace) : H), K.core_mem (v M)⟩ - (u n : Hseq n) =
          (ClosedQuadraticForm.FormSpace.inclusion (Qseq n))
            (K.formSpaceHilbertConvergence.embed n (v M) - u n) := by
      rw [ClosedQuadraticForm.FormSpace.inclusion_apply, ClosedQuadraticForm.FormSpace.coe_sub]
      rfl
    rw [heq]
    exact (ClosedQuadraticForm.FormSpace.norm_inclusion_apply_le (Qseq n) _).trans_lt hn

/-- Strong convergence in the form Hilbert spaces implies convergence of the quadratic form
evaluations. -/
theorem KolesnikovConvergence.TendstoStrong_formSpace_tendsto_eval
    (K : KolesnikovConvergence C Qseq Q)
    {u : ∀ n, (Qseq n).FormSpace} {u₀ : Q.FormSpace}
    (hu : K.formSpaceHilbertConvergence.TendstoStrong u u₀) :
    Tendsto (fun n ↦ (Qseq n).eval (u n : Hseq n)) atTop (𝓝 (Q.eval (u₀ : H))) := by
  have hH : C.TendstoStrong (fun n ↦ (u n : Hseq n)) (u₀ : H) :=
    K.TendstoStrong_formSpace_implies_H hu
  have h1 : Tendsto (fun n ↦ ‖u n‖ ^ 2) atTop (𝓝 (‖u₀‖ ^ 2)) := hu.tendsto_norm.pow 2
  have h2 : Tendsto (fun n ↦ ‖(u n : Hseq n)‖ ^ 2) atTop (𝓝 (‖(u₀ : H)‖ ^ 2)) :=
    hH.tendsto_norm.pow 2
  have hdiff : Tendsto (fun n ↦ (Qseq n).bilinear (u n).val (u n).val) atTop
      (𝓝 (Q.bilinear u₀.val u₀.val)) := by
    have h := h1.sub h2
    have hsimp : ∀ n, ‖u n‖ ^ 2 - ‖(u n : Hseq n)‖ ^ 2 =
        (Qseq n).bilinear (u n).val (u n).val := fun n ↦ by
      rw [ClosedQuadraticForm.FormSpace.norm_sq_eq]; ring
    have hsimp₀ : ‖u₀‖ ^ 2 - ‖(u₀ : H)‖ ^ 2 = Q.bilinear u₀.val u₀.val := by
      rw [ClosedQuadraticForm.FormSpace.norm_sq_eq]; ring
    simpa only [hsimp, hsimp₀] using h
  simpa only [ClosedQuadraticForm.eval_coe_formSpace] using EReal.tendsto_coe.mpr hdiff

end KolesnikovAPI

end KolesnikovConvergence

/-! ### Repaired Kolesnikov criterion for Mosco convergence -/

section MoscoOfKolesnikov

/-- **Repaired Kolesnikov theorem**: `KolesnikovConvergence` together with `H¹`-weak
convergence along **every strictly increasing subsequence** of `H`-weakly convergent sequences with
uniformly bounded form values implies Mosco convergence `C.TendstoMoscoForm Qseq Q`. -/
theorem mosco_of_kolesnikov
    {H : Type u} {Hseq : ℕ → Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [∀ n, NormedAddCommGroup (Hseq n)] [∀ n, InnerProductSpace ℝ (Hseq n)]
    [∀ n, CompleteSpace (Hseq n)]
    {C : HilbertConvergence H Hseq}
    {Qseq : ∀ n, ClosedQuadraticForm (Hseq n)}
    {Q : ClosedQuadraticForm H}
    (K : KolesnikovConvergence C Qseq Q)
    (hweak : ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (f : ∀ k, Hseq (φ k)) (f₀ : H),
      (C.subseq hφ).TendstoWeak f f₀ →
      ∀ (B : ℝ) (hf : ∀ k, (Qseq (φ k)).eval (f k) ≤ (B : EReal)),
        ∃ hf₀ : f₀ ∈ Q.domain,
          (K.formSpaceHilbertConvergence.subseq hφ).TendstoWeak
            (fun k ↦ ⟨⟨f k, ((Qseq (φ k)).eval_ne_top_iff (f k)).mp
              ((hf k).trans_lt (EReal.coe_lt_top B)).ne⟩⟩)
            ⟨⟨f₀, hf₀⟩⟩) :
    C.TendstoMoscoForm Qseq Q := by
  rw [HilbertConvergence.tendstoMoscoForm_def]
  refine ⟨fun u u₀ hu ↦ ?_, fun u₀ ↦ ?_⟩
  · by_contra! hlt
    have hnonneg : (0 : EReal) ≤ liminf (fun n ↦ (Qseq n).eval (u n)) atTop :=
      le_liminf_of_le (h := Filter.Eventually.of_forall fun n ↦ (Qseq n).eval_nonneg (u n))
    cases hL : liminf (fun n ↦ (Qseq n).eval (u n)) atTop with
    | bot =>
      rw [hL] at hnonneg
      exact not_le_of_gt EReal.bot_lt_zero hnonneg
    | top =>
      rw [hL] at hlt
      exact not_top_lt hlt
    | coe r =>
      have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop,
          (Qseq n).eval (u n) < ((r + 1 / (k + 1 : ℝ) : ℝ) : EReal) := by
        intro k
        by_contra hnot
        rw [Filter.not_frequently] at hnot
        have hge : ((r + 1 / (k + 1 : ℝ) : ℝ) : EReal) ≤
            liminf (fun n ↦ (Qseq n).eval (u n)) atTop := by
          refine le_liminf_of_le (h := ?_)
          filter_upwards [hnot] with n hn
          exact not_lt.mp hn
        rw [hL, EReal.coe_le_coe_iff] at hge
        have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
        linarith
      obtain ⟨φ, hφ, hφ_lt⟩ := exists_strictMono_subseq_of_frequently hfreq
      have hφ_le : ∀ k : ℕ, (Qseq (φ k)).eval (u (φ k)) ≤ ((r + 1 : ℝ) : EReal) := by
        intro k
        have h1 : 1 / (k + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        exact (hφ_lt k).le.trans (EReal.coe_le_coe_iff.mpr (by linarith))
      obtain ⟨hf₀, hu_weak⟩ := hweak φ hφ (fun k ↦ u (φ k)) u₀ (hu.subseq hφ) (r + 1) hφ_le
      let u_form : ∀ k, (Qseq (φ k)).FormSpace := fun k ↦
        ⟨⟨u (φ k), ((Qseq (φ k)).eval_ne_top_iff (u (φ k))).mp
          ((hφ_le k).trans_lt (EReal.coe_lt_top (r + 1))).ne⟩⟩
      let u₀_form : Q.FormSpace := ⟨⟨u₀, hf₀⟩⟩
      let Ksub := K.subseq hφ
      have hu_weak' : Ksub.formSpaceHilbertConvergence.TendstoWeak u_form u₀_form := hu_weak
      obtain ⟨z, hz⟩ := Ksub.formSpaceHilbertConvergence.exists_tendstoStrong u₀_form
      have hz_H : (C.subseq hφ).TendstoStrong (fun k ↦ (z k : Hseq (φ k))) u₀ :=
        Ksub.TendstoStrong_formSpace_implies_H hz
      have hbilin_diff : ∀ k : ℕ,
          2 * (⟪u_form k, z k⟫_ℝ - ⟪(u_form k : Hseq (φ k)), (z k : Hseq (φ k))⟫_ℝ) -
            (‖z k‖ ^ 2 - ‖(z k : Hseq (φ k))‖ ^ 2) ≤
            (Qseq (φ k)).bilinear (u_form k).val (u_form k).val := by
        intro k
        have h0 : 0 ≤ (Qseq (φ k)).bilinear (u_form k - z k).val (u_form k - z k).val :=
          (Qseq (φ k)).nonneg _
        have hexp :
            (Qseq (φ k)).bilinear (u_form k - z k).val (u_form k - z k).val =
              (Qseq (φ k)).bilinear (u_form k).val (u_form k).val -
              2 * (Qseq (φ k)).bilinear (u_form k).val (z k).val +
              (Qseq (φ k)).bilinear (z k).val (z k).val := by
          simp only [ClosedQuadraticForm.FormSpace.val_sub, map_sub, LinearMap.sub_apply]
          rw [(Qseq (φ k)).symm (z k).val (u_form k).val]
          ring
        have hcross : (Qseq (φ k)).bilinear (u_form k).val (z k).val =
            ⟪u_form k, z k⟫_ℝ - ⟪(u_form k : Hseq (φ k)), (z k : Hseq (φ k))⟫_ℝ := by
          rw [ClosedQuadraticForm.FormSpace.inner_def]; ring
        have hdiag : (Qseq (φ k)).bilinear (z k).val (z k).val =
            ‖z k‖ ^ 2 - ‖(z k : Hseq (φ k))‖ ^ 2 := by
          rw [ClosedQuadraticForm.FormSpace.norm_sq_eq]; ring
        linarith
      have hlim_H1 : Tendsto (fun k ↦ ⟪u_form k, z k⟫_ℝ) atTop (𝓝 ⟪u₀_form, u₀_form⟫_ℝ) :=
        ((HilbertConvergence.tendstoWeak_def _ _ _).mp hu_weak') z u₀_form hz
      have hlim_H : Tendsto (fun k ↦ ⟪(u_form k : Hseq (φ k)), (z k : Hseq (φ k))⟫_ℝ) atTop
          (𝓝 ⟪u₀, u₀⟫_ℝ) :=
        ((HilbertConvergence.tendstoWeak_def _ _ _).mp (hu.subseq hφ))
          (fun k ↦ (z k : Hseq (φ k))) u₀ hz_H
      have hlim_zn1 : Tendsto (fun k ↦ ‖z k‖ ^ 2) atTop (𝓝 (‖u₀_form‖ ^ 2)) :=
        hz.tendsto_norm.pow 2
      have hlim_znH : Tendsto (fun k ↦ ‖(z k : Hseq (φ k))‖ ^ 2) atTop (𝓝 (‖u₀‖ ^ 2)) :=
        hz_H.tendsto_norm.pow 2
      have hlim_lhs :
          Tendsto (fun k ↦
            2 * (⟪u_form k, z k⟫_ℝ - ⟪(u_form k : Hseq (φ k)), (z k : Hseq (φ k))⟫_ℝ) -
              (‖z k‖ ^ 2 - ‖(z k : Hseq (φ k))‖ ^ 2))
            atTop (𝓝 (Q.bilinear ⟨u₀, hf₀⟩ ⟨u₀, hf₀⟩)) := by
        have hcomb := ((hlim_H1.sub hlim_H).const_mul 2).sub (hlim_zn1.sub hlim_znH)
        have hval :
            2 * (⟪u₀_form, u₀_form⟫_ℝ - ⟪u₀, u₀⟫_ℝ) - (‖u₀_form‖ ^ 2 - ‖u₀‖ ^ 2) =
              Q.bilinear ⟨u₀, hf₀⟩ ⟨u₀, hf₀⟩ := by
          rw [ClosedQuadraticForm.FormSpace.inner_def, ClosedQuadraticForm.FormSpace.norm_sq_eq]
          change 2 * (⟪u₀, u₀⟫_ℝ + Q.bilinear ⟨u₀, hf₀⟩ ⟨u₀, hf₀⟩ - ⟪u₀, u₀⟫_ℝ) -
            (‖u₀‖ ^ 2 + Q.bilinear ⟨u₀, hf₀⟩ ⟨u₀, hf₀⟩ - ‖u₀‖ ^ 2) =
            Q.bilinear ⟨u₀, hf₀⟩ ⟨u₀, hf₀⟩
          ring
        simpa only [hval] using hcomb
      have hlim_rhs : Tendsto (fun k : ℕ ↦ r + 1 / (k + 1 : ℝ)) atTop (𝓝 r) := by
        simpa only [add_zero] using
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hle_r : Q.bilinear ⟨u₀, hf₀⟩ ⟨u₀, hf₀⟩ ≤ r := by
        refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall fun k ↦ ?_)
        have hk : (Qseq (φ k)).bilinear (u_form k).val (u_form k).val < r + 1 / (k + 1 : ℝ) := by
          have hk' := hφ_lt k
          rw [(Qseq (φ k)).eval_of_mem (u_form k).val.property] at hk'
          exact EReal.coe_lt_coe_iff.mp hk'
        exact (hbilin_diff k).trans hk.le
      rw [hL, Q.eval_of_mem hf₀, EReal.coe_lt_coe_iff] at hlt
      exact hlt.not_ge hle_r
  · by_cases hu₀ : u₀ ∈ Q.domain
    · obtain ⟨u_form, hu_form⟩ := K.formSpaceHilbertConvergence.exists_tendstoStrong ⟨⟨u₀, hu₀⟩⟩
      refine ⟨fun n ↦ (u_form n : Hseq n), K.TendstoStrong_formSpace_implies_H hu_form, ?_⟩
      simpa only [ClosedQuadraticForm.FormSpace.coe_mk] using
        K.TendstoStrong_formSpace_tendsto_eval hu_form
    · obtain ⟨u, hu⟩ := C.exists_tendstoStrong u₀
      refine ⟨u, hu, ?_⟩
      rw [Q.eval_of_not_mem hu₀]
      by_contra hnot
      have hB : ∃ B : ℝ, ∃ᶠ n in atTop, (Qseq n).eval (u n) ≤ (B : EReal) := by
        have hnot_ev : ¬ ∀ b : ℝ, ∀ᶠ n in atTop, (b : EReal) < (Qseq n).eval (u n) := fun hall ↦
          hnot (EReal.tendsto_nhds_top_iff_real.mpr hall)
        push Not at hnot_ev
        exact hnot_ev
      obtain ⟨B, hfreq⟩ := hB
      obtain ⟨φ, hφ, hφ_le⟩ := exists_strictMono_subseq_of_frequently (fun _ ↦ hfreq)
      obtain ⟨hf₀, -⟩ :=
        hweak φ hφ (fun k ↦ u (φ k)) u₀ (hu.subseq hφ).tendstoWeak B hφ_le
      exact hu₀ hf₀

end MoscoOfKolesnikov

/-! ### Sharpness and errata counterexamples on `ℓ²(ℕ)` -/

section Counterexamples

private abbrev L2Seq := lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable def eVec (m : ℕ) : L2Seq := lp.single 2 m (1 : ℝ)

private theorem eVec_apply_self (m : ℕ) : eVec m m = 1 := by simp [eVec]

private theorem eVec_apply_ne {m j : ℕ} (h : m ≠ j) : eVec m j = 0 := by
  rw [eVec, lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ) h.symm]

private theorem inner_eVec_left (m : ℕ) (u : L2Seq) : ⟪eVec m, u⟫_ℝ = u m := by
  simp [eVec, lp.inner_single_left]

private theorem inner_eVec_right (u : L2Seq) (m : ℕ) : ⟪u, eVec m⟫_ℝ = u m := by
  simp [eVec, lp.inner_single_right]

private theorem norm_eVec (m : ℕ) : ‖eVec m‖ = 1 := by
  have hsq : ‖eVec m‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eVec_right, eVec_apply_self]
  nlinarith [norm_nonneg (eVec m)]

private theorem abs_apply_le_norm (u : L2Seq) (m : ℕ) : |u m| ≤ ‖u‖ := by
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (p := 2) two_ne_zero u m

private theorem coord_sq_le_norm_sq (u : L2Seq) (m : ℕ) : u m ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [← sq_abs (u m)]
  exact sq_le_sq' (by linarith [norm_nonneg u, abs_nonneg (u m)]) (abs_apply_le_norm u m)

private theorem four_pow_half_pow_sq (m : ℕ) : (4 : ℝ) ^ m * ((2 : ℝ)⁻¹ ^ m) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]; norm_num

private theorem l2_coord_sq_summable (u : L2Seq) : Summable fun m : ℕ ↦ u m ^ 2 :=
  (lp.summable_inner (𝕜 := ℝ) u u).congr fun m ↦ by simp [sq]

private theorem l2_norm_sq_eq_tsum (u : L2Seq) : ‖u‖ ^ 2 = ∑' m : ℕ, u m ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]; congr 1; ext m; simp [sq]

private theorem l2_coord_tendsto_zero (u : L2Seq) :
    Tendsto (fun n : ℕ ↦ u (n + 1)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ ↦ u (n + 1) ^ 2) atTop (𝓝 0) :=
    (l2_coord_sq_summable u).tendsto_atTop_zero.comp
      (strictMono_nat_of_lt_succ fun n ↦ by omega).tendsto_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hsq.eventually (Metric.ball_mem_nhds 0 (pow_pos hε 2))] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), ← sq_abs] at hn
  rw [Real.dist_eq, sub_zero]
  exact lt_of_pow_lt_pow_left₀ (2 : ℕ) hε.le hn

private theorem tail_tsum_lt {g : ℕ → ℝ} (hg : Summable g) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∑' m : ℕ, g (m + M) < ε := by
  have htail : Tendsto (fun M : ℕ ↦ ∑' m, g m - ∑ m ∈ Finset.range M, g m) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' m, g m)).sub hg.hasSum.tendsto_sum_nat
  obtain ⟨M, hM⟩ := (htail.eventually (Iio_mem_nhds hε)).exists
  exact ⟨M, by linarith [hg.sum_add_tsum_nat_add M]⟩

private theorem xi_fatou_bound {u : ℕ → L2Seq} {u₀ : ℕ → ℝ} {B : ℝ}
    (hu : ∀ k, Summable fun m : ℕ ↦ (4 : ℝ) ^ m * u k m ^ 2)
    (hB : ∀ k, (∑' m : ℕ, (4 : ℝ) ^ m * u k m ^ 2) ≤ B)
    (hcoord : ∀ m, Tendsto (fun k ↦ u k m) atTop (𝓝 (u₀ m))) :
    (Summable fun m : ℕ ↦ (4 : ℝ) ^ m * u₀ m ^ 2) ∧
      (∑' m : ℕ, (4 : ℝ) ^ m * u₀ m ^ 2) ≤ B := by
  have hnn : ∀ (v : ℕ → ℝ) (m : ℕ), 0 ≤ (4 : ℝ) ^ m * v m ^ 2 := fun v m ↦
    mul_nonneg (pow_nonneg (by positivity) m) (sq_nonneg _)
  have hrange : ∀ M : ℕ, ∑ m ∈ Finset.range M, (4 : ℝ) ^ m * u₀ m ^ 2 ≤ B := fun M ↦ by
    have hfin := tendsto_finset_sum_real (Finset.range M) fun m _ ↦
      ((hcoord m).pow 2).const_mul ((4 : ℝ) ^ m)
    refine le_of_tendsto hfin (Filter.Eventually.of_forall fun k ↦ ?_)
    exact ((hu k).sum_le_tsum (Finset.range M) fun m _ ↦ hnn _ m).trans (hB k)
  exact ⟨summable_of_sum_range_le (hnn u₀) hrange, Real.tsum_le_of_sum_range_le (hnn u₀) hrange⟩

private noncomputable def xiDomain : Submodule ℝ L2Seq where
  carrier := { u : L2Seq | Summable fun m : ℕ ↦ (4 : ℝ) ^ m * (u m) ^ 2 }
  zero_mem' := (summable_zero (α := ℝ)).congr fun m ↦ by
    change (0 : ℝ) = (4 : ℝ) ^ m * ((0 : L2Seq) m) ^ 2
    rw [FunLike.coe_zero, Pi.zero_apply]; norm_num
  add_mem' {a b} ha hb := by
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (pow_nonneg (by positivity) m)
      (sq_nonneg _)) (fun m ↦ ?_) ((ha.mul_left 2).add (hb.mul_left 2))
    have hpow : (0 : ℝ) ≤ (4 : ℝ) ^ m := pow_nonneg (by positivity) m
    change (4 : ℝ) ^ m * (a m + b m) ^ 2 ≤
      2 * ((4 : ℝ) ^ m * (a m) ^ 2) + 2 * ((4 : ℝ) ^ m * (b m) ^ 2)
    nlinarith [sq_nonneg (a m - b m)]
  smul_mem' c {a} ha := (ha.mul_left (c ^ 2)).congr fun m ↦ by
    change c ^ 2 * ((4 : ℝ) ^ m * (a m) ^ 2) = (4 : ℝ) ^ m * (c * a m) ^ 2; ring

private theorem xiSummable_mul (u v : xiDomain) :
    Summable fun m : ℕ ↦ (4 : ℝ) ^ m * (u : L2Seq) m * (v : L2Seq) m := by
  refine Summable.of_norm_bounded ((u.property.add v.property).div_const 2) fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by positivity) m), mul_assoc]
  have hpow : (0 : ℝ) ≤ (4 : ℝ) ^ m := pow_nonneg (by positivity) m
  nlinarith [sq_nonneg (|(u : L2Seq) m| - |(v : L2Seq) m|),
    sq_abs ((u : L2Seq) m), sq_abs ((v : L2Seq) m)]

private noncomputable def xiBilin : xiDomain →ₗ[ℝ] xiDomain →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ ∑' m : ℕ, (4 : ℝ) ^ m * (u : L2Seq) m * (v : L2Seq) m
      map_add' := fun v w ↦ by
        rw [← (xiSummable_mul u v).tsum_add (xiSummable_mul u w)]
        refine tsum_congr fun m ↦ ?_; simp only [Submodule.coe_add, FunLike.coe_add, Pi.add_apply]
        ring
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
        simp only [Submodule.coe_smul_of_tower, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring }
  map_add' u₁ u₂ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← (xiSummable_mul u₁ v).tsum_add (xiSummable_mul u₂ v)]
    refine tsum_congr fun m ↦ ?_; simp only [Submodule.coe_add, FunLike.coe_add, Pi.add_apply]; ring
  map_smul' c u := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    simp only [Submodule.coe_smul_of_tower, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

private theorem xiBilin_self (u : xiDomain) :
    xiBilin u u = ∑' m : ℕ, (4 : ℝ) ^ m * (u : L2Seq) m ^ 2 := by
  dsimp only [xiBilin, LinearMap.coe_mk, AddHom.coe_mk]; congr 1; ext m; ring

private theorem xiBilin_symm (u v : xiDomain) : xiBilin u v = xiBilin v u := by
  dsimp only [xiBilin, LinearMap.coe_mk, AddHom.coe_mk]; congr 1; ext m; ring

private theorem xiBilin_nonneg (u : xiDomain) : 0 ≤ xiBilin u u := by
  rw [xiBilin_self]
  exact tsum_nonneg fun m ↦ mul_nonneg (pow_nonneg (by positivity) m) (sq_nonneg _)

private theorem xi_complete (u : ℕ → xiDomain)
    (hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ‖(u m : L2Seq) - (u n : L2Seq)‖ ^ 2 + xiBilin (u m - u n) (u m - u n) < ε) :
    ∃ u₀ : xiDomain,
      Tendsto (fun n ↦ (u n : L2Seq)) atTop (𝓝 (u₀ : L2Seq)) ∧
      Tendsto (fun n ↦ xiBilin (u n - u₀) (u n - u₀)) atTop (𝓝 0) := by
  have hL2 : CauchySeq (fun n ↦ (u n : L2Seq)) := by
    rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨N, hN⟩ := hcauchy (ε ^ 2) (pow_pos hε 2)
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hpq := hN p hp q hq; have hnn := xiBilin_nonneg (u p - u q)
    rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ (2 : ℕ) hε.le (by linarith)
  obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hL2
  have hcoord : ∀ m : ℕ, Tendsto (fun n ↦ (u n : L2Seq) m) atTop (𝓝 (u₀ m)) := fun m ↦ by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hu₀.eventually (Metric.ball_mem_nhds u₀ hε)] with n hn
    rw [dist_eq_norm] at hn; rw [Real.dist_eq]
    exact (abs_apply_le_norm ((u n : L2Seq) - u₀) m).trans_lt hn
  have hbound : ∀ ε > 0, ∃ N, ∀ p ≥ N,
      (Summable fun m : ℕ ↦ (4 : ℝ) ^ m * ((u p : L2Seq) m - u₀ m) ^ 2) ∧
        (∑' m : ℕ, (4 : ℝ) ^ m * ((u p : L2Seq) m - u₀ m) ^ 2) ≤ ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun p hp ↦ xi_fatou_bound (u := fun k ↦ ((u p - u (k + N) : xiDomain) : L2Seq))
      (u₀ := fun m ↦ (u p : L2Seq) m - u₀ m) (B := ε) (fun k ↦ (u p - u (k + N)).property)
      (fun k ↦ by
        have hpq := hN p hp (k + N) (Nat.le_add_left N k); rw [← xiBilin_self]
        linarith [sq_nonneg ‖(u p : L2Seq) - (u (k + N) : L2Seq)‖])
      (fun m ↦ by
        simpa only [Function.comp_def, Submodule.coe_sub, FunLike.coe_sub, Pi.sub_apply] using
          (tendsto_const_nhds (x := (u p : L2Seq) m)).sub
            ((hcoord m).comp (tendsto_add_atTop_nat N)))⟩
  have hu₀_mem : u₀ ∈ xiDomain := by
    obtain ⟨N, hN⟩ := hbound 1 zero_lt_one
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (pow_nonneg (by positivity) m)
      (sq_nonneg _)) (fun m ↦ ?_) (((u N).property.mul_left 2).add ((hN N le_rfl).1.mul_left 2))
    have hpow : (0 : ℝ) ≤ (4 : ℝ) ^ m := pow_nonneg (by positivity) m
    nlinarith [sq_nonneg (2 * (u N : L2Seq) m - u₀ m)]
  refine ⟨⟨u₀, hu₀_mem⟩, hu₀, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hbound (ε / 2) (half_pos hε)
  refine Filter.eventually_atTop.mpr ⟨N, fun p hp ↦ ?_⟩
  have hle : xiBilin (u p - ⟨u₀, hu₀_mem⟩) (u p - ⟨u₀, hu₀_mem⟩) ≤ ε / 2 := by
    rw [xiBilin_self]; exact (hN p hp).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (xiBilin_nonneg _)]; linarith

private noncomputable def xiForm : ClosedQuadraticForm L2Seq where
  domain := xiDomain; bilinear := xiBilin; symm := xiBilin_symm
  nonneg := xiBilin_nonneg; complete := xi_complete

private noncomputable def yVec (k : ℕ) : L2Seq :=
  ∑ m ∈ Finset.range (k + 1), ((2 : ℝ)⁻¹ ^ m) • eVec m

private theorem yVec_apply (k i : ℕ) :
    yVec k i = if i < k + 1 then (2 : ℝ)⁻¹ ^ i else 0 := by
  dsimp only [yVec]
  change lp.evalₗ (E := fun _ : ℕ ↦ ℝ) (𝕜 := ℝ) (p := 2) i
    (∑ m ∈ Finset.range (k + 1), ((2 : ℝ)⁻¹ ^ m) • eVec m) = _
  rw [map_sum]
  have hterm : ∀ m, lp.evalₗ (E := fun _ : ℕ ↦ ℝ) (𝕜 := ℝ) (p := 2) i
      (((2 : ℝ)⁻¹ ^ m) • eVec m) = if m = i then (2 : ℝ)⁻¹ ^ i else 0 := fun m ↦ by
    rw [map_smul]; change ((2 : ℝ)⁻¹ ^ m) * (eVec m i) = _
    by_cases hmi : m = i
    · subst hmi; simp only [eVec_apply_self, mul_one, ↓reduceIte]
    · rw [eVec_apply_ne hmi, mul_zero]; simp only [hmi, ↓reduceIte]
  simp_rw [hterm]; rw [Finset.sum_ite_eq']; simp only [Finset.mem_range]

private theorem yVec_mem_xiDomain (k : ℕ) : yVec k ∈ xiDomain := by
  refine summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  simp only [yVec_apply, hm, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero]

private theorem norm_yVec_ge_one (k : ℕ) : 1 ≤ ‖yVec k‖ := by
  simpa only [yVec_apply, Nat.zero_lt_succ, ↓reduceIte, pow_zero, abs_one] using
    abs_apply_le_norm (yVec k) 0

private theorem xiBilin_yVec_self (k : ℕ) :
    xiBilin ⟨yVec k, yVec_mem_xiDomain k⟩ ⟨yVec k, yVec_mem_xiDomain k⟩ = (k + 1 : ℝ) := by
  rw [xiBilin_self, tsum_eq_sum (s := Finset.range (k + 1)) fun m hm ↦ by
    rw [Finset.mem_range] at hm; simp only [yVec_apply, hm, ↓reduceIte, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]]
  have hterm : ∀ m ∈ Finset.range (k + 1), (4 : ℝ) ^ m * (yVec k m) ^ 2 = (1 : ℝ) := fun m hm ↦ by
    rw [Finset.mem_range] at hm
    rw [yVec_apply, ite_eq_left_iff.mpr fun h ↦ absurd hm h, four_pow_half_pow_sq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast; ring

private theorem xiBilin_yVec_right (u : xiDomain) (k : ℕ) :
    xiBilin u ⟨yVec k, yVec_mem_xiDomain k⟩ =
      ∑ m ∈ Finset.range (k + 1), (2 : ℝ) ^ m * (u : L2Seq) m := by
  dsimp only [xiBilin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [tsum_eq_sum (s := Finset.range (k + 1)) fun m hm ↦ by
    rw [Finset.mem_range] at hm; simp only [yVec_apply, hm, ↓reduceIte, mul_zero]]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm; simp only [yVec_apply, hm, ↓reduceIte]
  rw [mul_assoc, mul_comm ((u : L2Seq) m), ← mul_assoc, ← mul_pow]; norm_num

private noncomputable def xiOddBilin (k : ℕ) : xiDomain →ₗ[ℝ] xiDomain →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ xiBilin u v - (xiBilin u ⟨yVec (k + 1), yVec_mem_xiDomain (k + 1)⟩ *
        xiBilin v ⟨yVec (k + 1), yVec_mem_xiDomain (k + 1)⟩) / (k + 2 : ℝ)
      map_add' := fun v w ↦ by simp only [map_add, LinearMap.add_apply]; ring
      map_smul' := fun c v ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' u₁ u₂ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; ring
  map_smul' c u := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_eq_mul,
      RingHom.id_apply]; ring

private theorem xiOddBilin_eq_orth (k : ℕ) (u v : xiDomain) :
    let y₁ : xiDomain := ⟨yVec (k + 1), yVec_mem_xiDomain (k + 1)⟩
    xiOddBilin k u v = xiBilin (u - (xiBilin u y₁ / (k + 2 : ℝ)) • y₁) v := by
  dsimp only [xiOddBilin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    xiBilin_symm ⟨yVec (k + 1), yVec_mem_xiDomain (k + 1)⟩ v]; ring

private theorem xiOddBilin_self_eq_orth (k : ℕ) (u : xiDomain) :
    let y₁ : xiDomain := ⟨yVec (k + 1), yVec_mem_xiDomain (k + 1)⟩
    xiOddBilin k u u =
      xiBilin (u - (xiBilin u y₁ / (k + 2 : ℝ)) • y₁) (u - (xiBilin u y₁ / (k + 2 : ℝ)) • y₁) := by
  dsimp only [xiOddBilin, LinearMap.coe_mk, AddHom.coe_mk]
  have hy₁ : xiBilin ⟨yVec (k + 1), yVec_mem_xiDomain (k + 1)⟩
      ⟨yVec (k + 1), yVec_mem_xiDomain (k + 1)⟩ = (k + 2 : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      xiBilin_yVec_self (k + 1)
  have hne : (k + 2 : ℝ) ≠ 0 := by positivity
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [xiBilin_symm ⟨yVec (k + 1), yVec_mem_xiDomain (k + 1)⟩ u, hy₁]; field_simp [hne]; ring

private noncomputable def cexQseq (n : ℕ) : ClosedQuadraticForm L2Seq where
  domain := xiDomain
  bilinear := if n % 2 = 0 then xiBilin else xiOddBilin (n / 2)
  symm u v := by
    split_ifs
    · exact xiBilin_symm u v
    · dsimp only [xiOddBilin, LinearMap.coe_mk, AddHom.coe_mk]; rw [xiBilin_symm u v, mul_comm]
  nonneg u := by
    split_ifs
    · exact xiBilin_nonneg u
    · rw [xiOddBilin_self_eq_orth]; exact xiBilin_nonneg _
  complete u hcauchy := by
    by_cases hmod : n % 2 = 0
    · simp only [hmod, ↓reduceIte] at hcauchy ⊢; exact xi_complete u hcauchy
    · simp only [hmod, ↓reduceIte] at hcauchy ⊢
      let k := n / 2; let y₁ : xiDomain := ⟨yVec (k + 1), yVec_mem_xiDomain (k + 1)⟩
      let S : ℝ := ∑ m ∈ Finset.range (k + 2), (2 : ℝ) ^ m; let Ck : ℝ := S ^ 2 / (k + 2 : ℝ)
      have hCk : 0 ≤ Ck := by positivity
      have hcomp : ∀ w : xiDomain,
          ‖(w : L2Seq)‖ ^ 2 + xiBilin w w ≤ (1 + Ck) * (‖(w : L2Seq)‖ ^ 2 + xiOddBilin k w w) :=
        fun w ↦ by
          have hyw : |xiBilin w y₁| ≤ S * ‖(w : L2Seq)‖ := by
            rw [xiBilin_yVec_right w (k + 1)]
            refine (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun m _ ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm)
            rw [abs_mul, abs_of_nonneg (pow_nonneg (by positivity) m)]
            exact mul_le_mul_of_nonneg_left (abs_apply_le_norm (w : L2Seq) m)
              (pow_nonneg (by positivity) m)
          have hsq : xiBilin w y₁ ^ 2 ≤ (S * ‖(w : L2Seq)‖) ^ 2 := by
            have hS : 0 ≤ S := Finset.sum_nonneg fun m _ ↦ pow_nonneg (by positivity) m
            rw [← sq_abs (xiBilin w y₁)]
            exact sq_le_sq' (by nlinarith [norm_nonneg (w : L2Seq), abs_nonneg (xiBilin w y₁)]) hyw
          have hsq_le : xiBilin w y₁ ^ 2 / (k + 2 : ℝ) ≤ Ck * ‖(w : L2Seq)‖ ^ 2 :=
            (div_le_div_of_nonneg_right hsq (by positivity)).trans_eq (by dsimp [Ck]; ring)
          have hdef : xiBilin w w = xiOddBilin k w w + xiBilin w y₁ ^ 2 / (k + 2 : ℝ) := by
            dsimp only [xiOddBilin, LinearMap.coe_mk, AddHom.coe_mk, y₁]; ring
          have hodd_nn : 0 ≤ xiOddBilin k w w := by
            rw [xiOddBilin_self_eq_orth]; exact xiBilin_nonneg _
          nlinarith
      have hcauchy_xi : ∀ ε > 0, ∃ N, ∀ p ≥ N, ∀ q ≥ N,
          ‖(u p : L2Seq) - (u q : L2Seq)‖ ^ 2 + xiBilin (u p - u q) (u p - u q) < ε := fun ε hε ↦ by
        obtain ⟨N, hN⟩ := hcauchy (ε / (1 + Ck)) (div_pos hε (by linarith))
        exact ⟨N, fun p hp q hq ↦ (hcomp (u p - u q)).trans_lt
          ((mul_lt_mul_of_pos_left (hN p hp q hq) (by linarith)).trans_eq
            (mul_div_cancel₀ ε (by linarith)))⟩
      obtain ⟨u₀, hu₀_lim, hu₀_xi⟩ := xi_complete u hcauchy_xi
      refine ⟨u₀, hu₀_lim, squeeze_zero (fun m ↦ ?_) (fun m ↦ ?_) hu₀_xi⟩
      · rw [xiOddBilin_self_eq_orth]; exact xiBilin_nonneg _
      · change xiOddBilin k (u m - u₀) (u m - u₀) ≤ xiBilin (u m - u₀) (u m - u₀)
        dsimp only [xiOddBilin, LinearMap.coe_mk, AddHom.coe_mk]
        have hsq : 0 ≤ xiBilin (u m - u₀) ⟨yVec (k + 1), yVec_mem_xiDomain (k + 1)⟩ *
            xiBilin (u m - u₀) ⟨yVec (k + 1), yVec_mem_xiDomain (k + 1)⟩ / (k + 2 : ℝ) :=
          div_nonneg (mul_self_nonneg _) (by positivity)
        linarith

private theorem cexQseq_bilinear_even (k : ℕ) (u v : (cexQseq (2 * k)).domain) :
    (cexQseq (2 * k)).bilinear u v =
      xiBilin ⟨(u : L2Seq), u.property⟩ ⟨(v : L2Seq), v.property⟩ := by
  change (if (2 * k) % 2 = 0 then xiBilin else xiOddBilin ((2 * k) / 2)) u v = _
  simp only [show (2 * k) % 2 = 0 from by omega, ↓reduceIte]; rfl

private theorem cexQseq_bilinear_odd (k : ℕ) (u v : (cexQseq (2 * k + 1)).domain) :
    (cexQseq (2 * k + 1)).bilinear u v =
      xiOddBilin k ⟨(u : L2Seq), u.property⟩ ⟨(v : L2Seq), v.property⟩ := by
  change (if (2 * k + 1) % 2 = 0 then xiBilin else xiOddBilin ((2 * k + 1) / 2)) u v = _
  simp only [show (2 * k + 1) % 2 ≠ 0 from by omega, ↓reduceIte,
    show (2 * k + 1) / 2 = k from by omega]; rfl

private theorem tendsto_xiBilin_of_bounded_of_coord_tendsto
    {h : ℕ → xiDomain} {h₀ : xiDomain} {B : ℝ} (hB : ∀ k, xiBilin (h k) (h k) ≤ B)
    (hcoord : ∀ m, Tendsto (fun k ↦ (h k : L2Seq) m) atTop (𝓝 ((h₀ : L2Seq) m)))
    (v : xiDomain) :
    Tendsto (fun k ↦ xiBilin (h k) v) atTop (𝓝 (xiBilin h₀ v)) := by
  have hh₀_le : xiBilin h₀ h₀ ≤ B := by
    rw [xiBilin_self]
    exact (xi_fatou_bound (u := fun k ↦ (h k : L2Seq)) (u₀ := (h₀ : L2Seq))
      (fun k ↦ (h k).property) (fun k ↦ by rw [← xiBilin_self]; exact hB k) hcoord).2
  have hB₀ : 0 ≤ B := (xiBilin_nonneg (h 0)).trans (hB 0)
  rw [Metric.tendsto_nhds]; intro ε hε
  let r : ℝ := 4 * (B + 1) / ε; have hr : 0 < r := by positivity
  let g : ℕ → ℝ := fun m ↦ (4 : ℝ) ^ m * (v : L2Seq) m ^ 2
  obtain ⟨M, hM_tail⟩ := tail_tsum_lt v.property (by positivity : 0 < ε / (4 * r))
  have hfin_tendsto := tendsto_finset_sum_real (Finset.range M) fun m _ ↦
    ((hcoord m).const_mul ((4 : ℝ) ^ m)).mul_const ((v : L2Seq) m)
  filter_upwards [hfin_tendsto.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with k hk
  rw [Real.dist_eq] at hk ⊢
  have htail_bound : ∀ u : xiDomain, xiBilin u u ≤ B →
      |∑' m : ℕ, (4 : ℝ) ^ (m + M) * (u : L2Seq) (m + M) * (v : L2Seq) (m + M)| < ε / 4 := by
    intro u huB; have hsum_add := (summable_nat_add_iff M).mpr (xiSummable_mul u v)
    have hmaj := (((summable_nat_add_iff M).mpr u.property).div_const (2 * r)).add
      (((summable_nat_add_iff M).mpr v.property).mul_left (r / 2))
    have hpt : ∀ m : ℕ,
        |(4 : ℝ) ^ (m + M) * (u : L2Seq) (m + M) * (v : L2Seq) (m + M)| ≤
          (4 : ℝ) ^ (m + M) * (u : L2Seq) (m + M) ^ 2 / (2 * r) + (r / 2) * g (m + M) := by
      intro m; have hpow : (0 : ℝ) ≤ (4 : ℝ) ^ (m + M) := pow_nonneg (by positivity) _
      have hsq : 0 ≤ (|(u : L2Seq) (m + M)| - r * |(v : L2Seq) (m + M)|) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs, mul_pow, sq_abs] at hsq
      have hm2 : 2 * r * (|(u : L2Seq) (m + M)| * |(v : L2Seq) (m + M)|) ≤
          (u : L2Seq) (m + M) ^ 2 + r ^ 2 * (v : L2Seq) (m + M) ^ 2 := by linarith
      have hd := div_le_div_of_nonneg_right hm2 (by positivity : 0 ≤ 2 * r)
      rw [mul_div_cancel_left₀ _ (by positivity : 2 * r ≠ 0)] at hd
      have ham : |(u : L2Seq) (m + M)| * |(v : L2Seq) (m + M)| ≤
          (u : L2Seq) (m + M) ^ 2 / (2 * r) + (r / 2) * (v : L2Seq) (m + M) ^ 2 := by
        linarith [show ((u : L2Seq) (m + M) ^ 2 + r ^ 2 * (v : L2Seq) (m + M) ^ 2) / (2 * r) =
          (u : L2Seq) (m + M) ^ 2 / (2 * r) + (r / 2) * (v : L2Seq) (m + M) ^ 2 by field_simp]
      rw [abs_mul, abs_mul, abs_of_nonneg hpow]
      nlinarith [show (4 : ℝ) ^ (m + M) * ((u : L2Seq) (m + M) ^ 2 / (2 * r) +
          (r / 2) * (v : L2Seq) (m + M) ^ 2) =
        (4 : ℝ) ^ (m + M) * (u : L2Seq) (m + M) ^ 2 / (2 * r) + (r / 2) * g (m + M) by
          dsimp [g]; ring]
    have htsum_abs := (norm_tsum_le_tsum_norm hsum_add.norm).trans
      (hsum_add.abs.tsum_le_tsum hpt hmaj)
    rw [Real.norm_eq_abs] at htsum_abs
    have hu_tail_le : ∑' m : ℕ, (4 : ℝ) ^ (m + M) * (u : L2Seq) (m + M) ^ 2 ≤ B := by
      have hhead_nn : 0 ≤ ∑ m ∈ Finset.range M, (4 : ℝ) ^ m * (u : L2Seq) m ^ 2 :=
        Finset.sum_nonneg fun m _ ↦ mul_nonneg (pow_nonneg (by positivity) _) (sq_nonneg _)
      rw [xiBilin_self] at huB; linarith [u.property.sum_add_tsum_nat_add M]
    have htsum_split :
        ∑' m : ℕ, ((4 : ℝ) ^ (m + M) * (u : L2Seq) (m + M) ^ 2 / (2 * r) + (r / 2) * g (m + M)) =
          (∑' m : ℕ, (4 : ℝ) ^ (m + M) * (u : L2Seq) (m + M) ^ 2) / (2 * r) +
            (r / 2) * ∑' m : ℕ, g (m + M) := by
      rw [(((summable_nat_add_iff M).mpr u.property).div_const (2 * r)).tsum_add
        (((summable_nat_add_iff M).mpr v.property).mul_left (r / 2)), tsum_div_const, tsum_mul_left]
    have hB_r : B / (2 * r) < ε / 8 := by
      have h1 : B / (2 * r) = ε * B / (8 * (B + 1)) := by dsimp [r]; field_simp; ring
      rw [h1, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hv_r : (r / 2) * ∑' m : ℕ, g (m + M) < ε / 8 :=
      (mul_lt_mul_of_pos_left hM_tail (by positivity)).trans_eq (by field_simp; ring)
    have hu_div := div_le_div_of_nonneg_right hu_tail_le (by positivity : 0 ≤ 2 * r)
    linarith
  have hsplit : ∀ u : xiDomain, xiBilin u v =
      ∑ m ∈ Finset.range M, (4 : ℝ) ^ m * (u : L2Seq) m * (v : L2Seq) m +
      ∑' m : ℕ, (4 : ℝ) ^ (m + M) * (u : L2Seq) (m + M) * (v : L2Seq) (m + M) := fun u ↦ by
    dsimp only [xiBilin, LinearMap.coe_mk, AddHom.coe_mk]
    exact ((xiSummable_mul u v).sum_add_tsum_nat_add M).symm
  rw [hsplit (h k), hsplit h₀]
  set Hk := ∑ m ∈ Finset.range M, (4 : ℝ) ^ m * (h k : L2Seq) m * (v : L2Seq) m
  set Tk := ∑' m : ℕ, (4 : ℝ) ^ (m + M) * (h k : L2Seq) (m + M) * (v : L2Seq) (m + M)
  set H₀ := ∑ m ∈ Finset.range M, (4 : ℝ) ^ m * (h₀ : L2Seq) m * (v : L2Seq) m
  set T₀ := ∑' m : ℕ, (4 : ℝ) ^ (m + M) * (h₀ : L2Seq) (m + M) * (v : L2Seq) (m + M)
  rw [show (Hk + Tk) - (H₀ + T₀) = (Hk - H₀) + (Tk - T₀) by ring]
  have hts : |Tk - T₀| < ε / 2 :=
    (abs_sub _ _).trans_lt (by linarith [htail_bound (h k) (hB k), htail_bound h₀ hh₀_le])
  exact (abs_add_le _ _).trans_lt (by linarith)

private noncomputable def cexIdC : HilbertConvergence L2Seq (fun _ ↦ L2Seq) :=
  HilbertConvergence.ofLinearIsometry (fun _ ↦ LinearIsometry.id)

private noncomputable def cexKolesnikov : KolesnikovConvergence cexIdC cexQseq xiForm where
  formCore := ⊤
  dense_formCore := dense_univ
  core_mem _ := trivial
  embed_mem_domain _ v := v.val.val.property
  tendsto_eval v := by
    let w : xiDomain := (v : xiForm.FormSpace).val
    change Tendsto (fun n ↦ (cexQseq n).eval (w : L2Seq)) atTop (𝓝 (xiForm.eval (w : L2Seq)))
    rw [xiForm.eval_coe w]; simp_rw [fun n ↦ (cexQseq n).eval_coe w]
    refine EReal.tendsto_coe.mpr (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
    let g : ℕ → ℝ := fun m ↦ (4 : ℝ) ^ m * (w : L2Seq) m ^ 2
    obtain ⟨M, hM_tail⟩ := tail_tsum_lt w.property (by positivity : 0 < ε / 4)
    let head : ℝ := ∑ m ∈ Finset.range M, (2 : ℝ) ^ m * (w : L2Seq) m
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * head ^ 2 / (ε / 2))
    refine Filter.eventually_atTop.mpr ⟨2 * max K₀ M + 1, fun n hn ↦ ?_⟩
    by_cases hmod : n % 2 = 0
    · have hbil : (cexQseq n).bilinear w w = xiBilin w w := by
        change (if n % 2 = 0 then xiBilin else xiOddBilin (n / 2)) w w = xiBilin w w
        simp only [hmod, ↓reduceIte]
      change dist ((cexQseq n).bilinear w w) (xiBilin w w) < ε
      rw [hbil, dist_self]; exact hε
    · set k := n / 2; have hkM : M ≤ k + 2 := by omega
      have hbil : (cexQseq n).bilinear w w = xiOddBilin k w w := by
        have hne : n = 2 * k + 1 := by omega
        change (if n % 2 = 0 then xiBilin else xiOddBilin k) w w = xiOddBilin k w w
        simp only [hmod, ↓reduceIte]
      rw [hbil]; dsimp only [xiOddBilin, LinearMap.coe_mk, AddHom.coe_mk]
      have hsub_eq : xiBilin w ⟨yVec (k + 1), yVec_mem_xiDomain (k + 1)⟩ =
          head + ∑ m ∈ Finset.Ico M (k + 2), (2 : ℝ) ^ m * (w : L2Seq) m := by
        rw [xiBilin_yVec_right w (k + 1)]
        exact (Finset.sum_range_add_sum_Ico (fun m ↦ (2 : ℝ) ^ m * (w : L2Seq) m) hkM).symm
      have htail_part : (∑ m ∈ Finset.Ico M (k + 2), (2 : ℝ) ^ m * (w : L2Seq) m) ^ 2 ≤
          (k + 2 : ℝ) * ∑' m : ℕ, g (m + M) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico M (k + 2))
          (fun _ ↦ (1 : ℝ)) (fun m ↦ (2 : ℝ) ^ m * (w : L2Seq) m)
        have h1 : ∑ m ∈ Finset.Ico M (k + 2), (1 : ℝ) ^ 2 ≤ (k + 2 : ℝ) := by
          simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
          exact_mod_cast (by omega : k + 2 - M ≤ k + 2)
        have htail_sum :
            ∑ m ∈ Finset.Ico M (k + 2), ((2 : ℝ) ^ m * (w : L2Seq) m) ^ 2 ≤
              ∑' m : ℕ, g (m + M) := by
          have hrew : ∑ m ∈ Finset.Ico M (k + 2), ((2 : ℝ) ^ m * (w : L2Seq) m) ^ 2 =
              ∑ m ∈ Finset.range (k + 2 - M), g (m + M) := by
            rw [Finset.range_eq_Ico, Finset.sum_Ico_add' g 0 (k + 2 - M) M, zero_add,
              show k + 2 - M + M = k + 2 from by omega]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num [g]
          rw [hrew]
          exact ((summable_nat_add_iff M).mpr w.property).sum_le_tsum _ fun m _ ↦
            mul_nonneg (pow_nonneg (by positivity) _) (sq_nonneg _)
        rw [show (∑ m ∈ Finset.Ico M (k + 2), (2 : ℝ) ^ m * (w : L2Seq) m) ^ 2 =
          (∑ m ∈ Finset.Ico M (k + 2), (1 : ℝ) * ((2 : ℝ) ^ m * (w : L2Seq) m)) ^ 2 by
            simp only [one_mul]]
        exact hcs.trans (mul_le_mul h1 htail_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by positivity))
      have hnum_sq : xiBilin w ⟨yVec (k + 1), yVec_mem_xiDomain (k + 1)⟩ ^ 2 ≤
          2 * head ^ 2 + 2 * (k + 2 : ℝ) * ∑' m : ℕ, g (m + M) := by
        rw [hsub_eq]
        nlinarith [sq_nonneg (head - ∑ m ∈ Finset.Ico M (k + 2), (2 : ℝ) ^ m * (w : L2Seq) m)]
      have hkpos : (0 : ℝ) < k + 2 := by positivity
      have hhead_lt : 2 * head ^ 2 / (k + 2 : ℝ) < ε / 2 := by
        rcases eq_or_ne head 0 with hh0 | _
        · rw [hh0]; norm_num; exact hε
        · have hpos_num : 0 < 2 * head ^ 2 := by positivity
          have hkgt : (K₀ : ℝ) < k + 2 := by exact_mod_cast (by omega : K₀ < k + 2)
          have hK₀_pos : (0 : ℝ) < K₀ := (div_pos hpos_num (half_pos hε)).trans hK₀
          exact (div_lt_div_of_pos_left hpos_num hK₀_pos hkgt).trans
            ((div_lt_iff₀ hK₀_pos).mpr
              ((div_lt_iff₀ (half_pos hε)).mp hK₀ |>.trans_eq (mul_comm _ _)))
      change |(xiBilin w w - xiBilin w ⟨yVec (k + 1), yVec_mem_xiDomain (k + 1)⟩ *
          xiBilin w ⟨yVec (k + 1), yVec_mem_xiDomain (k + 1)⟩ / (k + 2 : ℝ)) - xiBilin w w| < ε
      rw [show (xiBilin w w - xiBilin w ⟨yVec (k + 1), yVec_mem_xiDomain (k + 1)⟩ *
          xiBilin w ⟨yVec (k + 1), yVec_mem_xiDomain (k + 1)⟩ / (k + 2 : ℝ)) - xiBilin w w =
          -(xiBilin w ⟨yVec (k + 1), yVec_mem_xiDomain (k + 1)⟩ ^ 2 / (k + 2 : ℝ)) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
      have hdiv_le := div_le_div_of_nonneg_right hnum_sq hkpos.le
      rw [show (2 * head ^ 2 + 2 * (k + 2 : ℝ) * ∑' m : ℕ, g (m + M)) / (k + 2 : ℝ) =
        2 * head ^ 2 / (k + 2 : ℝ) + 2 * ∑' m : ℕ, g (m + M) by field_simp [hkpos.ne']] at hdiv_le
      linarith

/-- Explicit `ℓ²(ℕ)` counterexample showing that Kolesnikov's criterion with `H¹`-weak
convergence checked only for **full sequences** (`n : ℕ`) does not imply Mosco convergence. -/
theorem exists_fullSeq_kolesnikov_not_mosco :
    ∃ (C : HilbertConvergence (lp (fun _ : ℕ ↦ ℝ) 2) (fun _ ↦ lp (fun _ : ℕ ↦ ℝ) 2))
      (Qseq : ∀ _ : ℕ, ClosedQuadraticForm (lp (fun _ : ℕ ↦ ℝ) 2))
      (Q : ClosedQuadraticForm (lp (fun _ : ℕ ↦ ℝ) 2))
      (K : KolesnikovConvergence C Qseq Q),
      (∀ (f : ∀ _ : ℕ, lp (fun _ : ℕ ↦ ℝ) 2) (f₀ : lp (fun _ : ℕ ↦ ℝ) 2),
        C.TendstoWeak f f₀ →
        ∀ (B : ℝ) (hf : ∀ n, (Qseq n).eval (f n) ≤ (B : EReal)),
        ∃ hf₀ : f₀ ∈ Q.domain,
          K.formSpaceHilbertConvergence.TendstoWeak
            (fun n ↦ ⟨⟨f n, ((Qseq n).eval_ne_top_iff (f n)).mp
              ((hf n).trans_lt (EReal.coe_lt_top B)).ne⟩⟩)
            ⟨⟨f₀, hf₀⟩⟩) ∧
      ¬ C.TendstoMoscoForm Qseq Q := by
  refine ⟨cexIdC, cexQseq, xiForm, cexKolesnikov, fun f f₀ hf B hf_le ↦ ?_, fun hmosco ↦ ?_⟩
  · have hf_coord : ∀ m, Tendsto (fun n ↦ f n m) atTop (𝓝 (f₀ m)) := fun m ↦ by
      obtain ⟨-, hinner⟩ :=
        (HilbertConvergence.ofLinearIsometry_tendstoWeak_iff (fun _ ↦ LinearIsometry.id) f f₀).mp hf
      simpa only [LinearIsometry.id_apply, inner_eVec_right] using hinner (eVec m)
    have hf_mem : ∀ n, f n ∈ xiDomain := fun n ↦
      ((cexQseq n).eval_ne_top_iff (f n)).mp ((hf_le n).trans_lt (EReal.coe_lt_top B)).ne
    have hf_bil_le : ∀ n, (cexQseq n).bilinear ⟨f n, hf_mem n⟩ ⟨f n, hf_mem n⟩ ≤ B := fun n ↦ by
      have hn := hf_le n; rwa [(cexQseq n).eval_of_mem (hf_mem n), EReal.coe_le_coe_iff] at hn
    have heven_bil_le : ∀ k, xiBilin ⟨f (2 * k), hf_mem (2 * k)⟩ ⟨f (2 * k), hf_mem (2 * k)⟩ ≤ B :=
      fun k ↦ by have hk := hf_bil_le (2 * k); rw [cexQseq_bilinear_even] at hk; exact hk
    have hf₀_mem : f₀ ∈ xiDomain :=
      (xi_fatou_bound (u := fun k ↦ f (2 * k)) (u₀ := f₀) (B := B)
        (fun k ↦ hf_mem (2 * k)) (fun k ↦ by have hk := heven_bil_le k; rwa [xiBilin_self] at hk)
        fun m ↦ (hf_coord m).comp
          (strictMono_mul_left_of_pos (by norm_num : 0 < 2)).tendsto_atTop).1
    refine ⟨hf₀_mem, ?_⟩
    let f_form : ∀ n, (cexQseq n).FormSpace := fun n ↦ ⟨⟨f n, hf_mem n⟩⟩
    rw [HilbertConvergence.tendstoWeak_iff_bounded_and_embed]
    obtain ⟨M₀, hM₀_nn, hM₀⟩ := hf.bddAbove_norm
    refine ⟨⟨Real.sqrt (M₀ ^ 2 + B), fun n ↦ Real.le_sqrt_of_sq_le ?_⟩, fun v ↦ ?_⟩
    · rw [ClosedQuadraticForm.FormSpace.norm_sq_eq]
      exact add_le_add
        (sq_le_sq' (by linarith [norm_nonneg (f n), hM₀_nn]) (hM₀ n)) (hf_bil_le n)
    · let w_v : xiDomain := (v : xiForm.FormSpace).val
      have hv_H : Tendsto (fun n ↦ ⟪f n, (w_v : L2Seq)⟫_ℝ) atTop (𝓝 ⟪f₀, (w_v : L2Seq)⟫_ℝ) :=
        ((HilbertConvergence.tendstoWeak_def _ _ _).mp hf) (fun _ ↦ (w_v : L2Seq)) (w_v : L2Seq)
          ((HilbertConvergence.ofLinearIsometry_tendstoStrong_iff _ _ _).mpr
            (by simp only [LinearIsometry.id_apply, sub_self, norm_zero, tendsto_const_nhds]))
      let gseq : ℕ → ℝ := fun n ↦ (cexQseq n).bilinear (f_form n).val ⟨(w_v : L2Seq), w_v.property⟩
      let L : ℝ := xiBilin ⟨f₀, hf₀_mem⟩ w_v
      have heven : Tendsto (fun k ↦ gseq (2 * k)) atTop (𝓝 L) := by
        have hsub : (fun k ↦ gseq (2 * k)) = fun k ↦ xiBilin ⟨f (2 * k), hf_mem (2 * k)⟩ w_v :=
          funext fun k ↦ by dsimp only [gseq, f_form]; rw [cexQseq_bilinear_even]; rfl
        rw [hsub]
        exact tendsto_xiBilin_of_bounded_of_coord_tendsto heven_bil_le
          (fun m ↦ by
            simpa only [Function.comp_def] using (hf_coord m).comp
              (strictMono_mul_left_of_pos (by norm_num : 0 < 2)).tendsto_atTop)
          w_v
      have hodd : Tendsto (fun k ↦ gseq (2 * k + 1)) atTop (𝓝 L) := by
        let u_k : ℕ → xiDomain := fun k ↦ ⟨f (2 * k + 1), hf_mem (2 * k + 1)⟩
        let y₁ : ℕ → xiDomain := fun k ↦ ⟨yVec (k + 1), yVec_mem_xiDomain (k + 1)⟩
        let α : ℕ → ℝ := fun k ↦ xiBilin (u_k k) (y₁ k) / (k + 2 : ℝ)
        let w_k : ℕ → xiDomain := fun k ↦ u_k k - α k • y₁ k
        have hw_bdd : ∀ k, xiBilin (w_k k) (w_k k) ≤ B := fun k ↦ by
          have hk := hf_bil_le (2 * k + 1); rw [cexQseq_bilinear_odd] at hk
          rwa [← xiOddBilin_self_eq_orth k (u_k k)]
        have hw_L2 : ∀ k, ‖(w_k k : L2Seq)‖ ≤ Real.sqrt B := fun k ↦ by
          refine Real.le_sqrt_of_sq_le ?_; rw [l2_norm_sq_eq_tsum]
          have hle : ∑' m : ℕ, (w_k k : L2Seq) m ^ 2 ≤ xiBilin (w_k k) (w_k k) := by
            rw [xiBilin_self]
            refine (l2_coord_sq_summable (w_k k : L2Seq)).tsum_le_tsum (fun m ↦ ?_)
              (w_k k).property
            have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
            nlinarith [sq_nonneg ((w_k k : L2Seq) m)]
          exact hle.trans (hw_bdd k)
        have hα_bdd : ∀ k, |α k| ≤ M₀ + Real.sqrt B := fun k ↦ by
          have hdiff : α k • (y₁ k : L2Seq) = (u_k k : L2Seq) - (w_k k : L2Seq) := by
            dsimp [w_k]; simp only [sub_sub_cancel]
          calc |α k| ≤ |α k| * ‖(y₁ k : L2Seq)‖ :=
                le_mul_of_one_le_right (abs_nonneg _) (norm_yVec_ge_one (k + 1))
            _ = ‖(u_k k : L2Seq) - (w_k k : L2Seq)‖ := by rw [← hdiff, norm_smul, Real.norm_eq_abs]
            _ ≤ ‖(u_k k : L2Seq)‖ + ‖(w_k k : L2Seq)‖ := norm_sub_le _ _
            _ ≤ M₀ + Real.sqrt B := add_le_add (hM₀ (2 * k + 1)) (hw_L2 k)
        have hw_sub_eq : ∀ k m, (w_k k : L2Seq) m =
            (u_k k : L2Seq) m - α k * (y₁ k : L2Seq) m := fun k m ↦ by
          change (lp.evalₗ (E := fun _ : ℕ ↦ ℝ) (𝕜 := ℝ) (p := 2) m)
            ((u_k k : L2Seq) - α k • (y₁ k : L2Seq)) = _
          rw [map_sub, map_smul, smul_eq_mul]; rfl
        have hα_zero : Tendsto α atTop (𝓝 0) := by
          by_contra hnot; rw [Metric.tendsto_nhds] at hnot; push Not at hnot
          obtain ⟨ε, hε, hfreq⟩ := hnot
          obtain ⟨φ₀, hφ₀, hφ₀_ge⟩ := exists_strictMono_subseq_of_frequently (fun _ ↦ hfreq)
          obtain ⟨α₀, -, ψ, hψ, hα_lim⟩ := isCompact_Icc.isSeqCompact (x := fun j ↦ α (φ₀ j))
            (fun j ↦ ⟨neg_le_of_abs_le (hα_bdd (φ₀ j)), le_of_abs_le (hα_bdd (φ₀ j))⟩)
          have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by
            have hlim' : Tendsto (fun j ↦ |α (φ₀ (ψ j))|) atTop (𝓝 0) := by
              simpa only [h0, abs_zero, Function.comp_apply] using hα_lim.abs
            obtain ⟨j, hj⟩ := (hlim'.eventually (Iio_mem_nhds hε)).exists
            have hge' : ε ≤ |α (φ₀ (ψ j))| := by
              simpa only [Real.dist_eq, sub_zero] using hφ₀_ge (ψ j)
            exact hge'.not_gt hj
          let φ := φ₀ ∘ ψ
          have hφ_tendsto : Tendsto φ atTop atTop := hφ₀.tendsto_atTop.comp hψ.tendsto_atTop
          have hw_coord : ∀ m : ℕ, Tendsto (fun j ↦ (w_k (φ j) : L2Seq) m) atTop
              (𝓝 (f₀ m - α₀ * (2 : ℝ)⁻¹ ^ m)) := fun m ↦ by
            have hu_m : Tendsto (fun j ↦ (u_k (φ j) : L2Seq) m) atTop (𝓝 (f₀ m)) :=
              (hf_coord m).comp <| tendsto_atTop_atTop.mpr fun K ↦ by
                obtain ⟨J, hJ⟩ := tendsto_atTop_atTop.mp hφ_tendsto K
                exact ⟨J, fun j hj ↦ by have := hJ j hj; omega⟩
            have hy_m : Tendsto (fun j ↦ (y₁ (φ j) : L2Seq) m) atTop (𝓝 ((2 : ℝ)⁻¹ ^ m)) := by
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [hφ_tendsto.eventually (eventually_ge_atTop m)] with j hj
              dsimp [y₁]; simp only [yVec_apply, show m < φ j + 1 + 1 from by omega, ↓reduceIte]
            simp_rw [hw_sub_eq]; exact hu_m.sub (hα_lim.mul hy_m)
          have hdiff_sum : Summable fun m : ℕ ↦ (4 : ℝ) ^ m * (f₀ m - α₀ * (2 : ℝ)⁻¹ ^ m) ^ 2 :=
            (xi_fatou_bound (u := fun j ↦ (w_k (φ j) : L2Seq))
              (u₀ := fun m ↦ f₀ m - α₀ * (2 : ℝ)⁻¹ ^ m) (B := B)
              (fun j ↦ (w_k (φ j)).property)
              (fun j ↦ by rw [← xiBilin_self]; exact hw_bdd (φ j)) hw_coord).1
          have hsum_alpha : Summable fun _ : ℕ ↦ α₀ ^ 2 := by
            refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
              ((hf₀_mem.mul_left 2).add (hdiff_sum.mul_left 2))
            have hpow : (0 : ℝ) ≤ (4 : ℝ) ^ m := pow_nonneg (by positivity) m
            have hterm : (4 : ℝ) ^ m * (α₀ * (2 : ℝ)⁻¹ ^ m) ^ 2 = α₀ ^ 2 := by
              rw [mul_pow, ← mul_assoc, mul_comm ((4 : ℝ) ^ m) (α₀ ^ 2), mul_assoc,
                four_pow_half_pow_sq, mul_one]
            nlinarith [sq_nonneg (2 * f₀ m - α₀ * (2 : ℝ)⁻¹ ^ m)]
          exact hα₀_ne (sq_eq_zero_iff.mp
            (tendsto_nhds_unique hsum_alpha.tendsto_atTop_zero tendsto_const_nhds).symm)
        have hw_coord : ∀ m : ℕ, Tendsto (fun k ↦ (w_k k : L2Seq) m) atTop (𝓝 (f₀ m)) := fun m ↦ by
          have hu_m := (hf_coord m).comp
            (strictMono_nat_of_lt_succ (f := fun k ↦ 2 * k + 1) fun k ↦ by omega).tendsto_atTop
          have hy_m : Tendsto (fun k ↦ (y₁ k : L2Seq) m) atTop (𝓝 ((2 : ℝ)⁻¹ ^ m)) := by
            refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩)
            dsimp [y₁]; simp only [yVec_apply, show m < k + 1 + 1 from by omega, ↓reduceIte]
          simp_rw [hw_sub_eq]
          simpa only [Function.comp_def, zero_mul, sub_zero] using hu_m.sub (hα_zero.mul hy_m)
        have hsub : (fun k ↦ gseq (2 * k + 1)) = fun k ↦ xiBilin (w_k k) w_v := funext fun k ↦ by
          dsimp only [gseq, f_form]; rw [cexQseq_bilinear_odd]; exact xiOddBilin_eq_orth k _ _
        rw [hsub]; exact tendsto_xiBilin_of_bounded_of_coord_tendsto hw_bdd hw_coord w_v
      have hv_bil : Tendsto gseq atTop (𝓝 L) := by
        rw [Metric.tendsto_nhds] at heven hodd ⊢; intro ε hε
        obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (heven ε hε)
        obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (hodd ε hε)
        refine Filter.eventually_atTop.mpr ⟨2 * max K₁ K₂ + 2, fun n hn ↦ ?_⟩
        rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [show k + k = 2 * k from by ring] at hk; subst hk; exact hK₁ k (by omega)
        · subst hk; exact hK₂ k (by omega)
      have hinner_eq :
          (fun n ↦ ⟪f_form n, cexKolesnikov.formSpaceHilbertConvergence.embed n v⟫_ℝ) =
            fun n ↦ ⟪f n, (w_v : L2Seq)⟫_ℝ + gseq n := funext fun n ↦ by
        rw [ClosedQuadraticForm.FormSpace.inner_def]
        exact congrArg₂ (· + ·) rfl (congrArg ((cexQseq n).bilinear _) (Subtype.ext rfl))
      rw [hinner_eq, ClosedQuadraticForm.FormSpace.inner_def, ClosedQuadraticForm.FormSpace.coe_mk]
      exact hv_H.add hv_bil
  · have hmem_f : Memℓp (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) 2 := by
      rw [memℓp_gen_iff (by norm_num)]
      have heq : (fun m : ℕ ↦ ‖(2 : ℝ)⁻¹ ^ m‖ ^ (2 : ENNReal).toReal) = fun m ↦ (4⁻¹ : ℝ) ^ m := by
        ext m; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ENNReal.toReal_ofNat,
          Real.rpow_two, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
      rw [heq]; exact summable_geometric_of_lt_one (by positivity) (by norm_num)
    let f : L2Seq := ⟨fun m ↦ (2 : ℝ)⁻¹ ^ m, hmem_f⟩
    let u : ℕ → L2Seq := fun n ↦ yVec (n / 2 + 1)
    have hu_strong : cexIdC.TendstoStrong u f := by
      rw [cexIdC, HilbertConvergence.ofLinearIsometry_tendstoStrong_iff]
      have hsq : Tendsto (fun n ↦ ‖u n - f‖ ^ 2) atTop (𝓝 0) := by
        have hgeom : Tendsto (fun n ↦ (4⁻¹ : ℝ) ^ (n / 2 + 2) * (4 / 3 : ℝ)) atTop (𝓝 0) := by
          have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4⁻¹ : ℝ)) (by positivity)
            (by norm_num)
          have hdiv : Tendsto (fun n : ℕ ↦ n / 2 + 2) atTop atTop :=
            tendsto_atTop_atTop.mpr fun K ↦ ⟨2 * K, fun n hn ↦ by omega⟩
          simpa only [Function.comp_def, zero_mul] using (hp.comp hdiv).mul_const (4 / 3 : ℝ)
        refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hgeom
        rw [l2_norm_sq_eq_tsum]
        have hsplit := (l2_coord_sq_summable (u n - f)).sum_add_tsum_nat_add (n / 2 + 2)
        have hhead : ∑ m ∈ Finset.range (n / 2 + 2), (u n m - f m) ^ 2 = 0 :=
          Finset.sum_eq_zero fun m hm ↦ by
            rw [Finset.mem_range] at hm
            have hum : u n m = (2 : ℝ)⁻¹ ^ m := by dsimp [u]; simp only [yVec_apply, hm, ↓reduceIte]
            have hfm : f m = (2 : ℝ)⁻¹ ^ m := rfl
            rw [hum, hfm, sub_self, sq, mul_zero]
        have htail : (fun m : ℕ ↦ (u n (m + (n / 2 + 2)) - f (m + (n / 2 + 2))) ^ 2) =
            fun m : ℕ ↦ (4⁻¹ : ℝ) ^ (n / 2 + 2) * (4⁻¹ : ℝ) ^ m := by
          ext m
          have hum : u n (m + (n / 2 + 2)) = 0 := by
            dsimp [u]
            simp only [yVec_apply, show ¬ (m + (n / 2 + 2) < n / 2 + 1 + 1) from by omega,
              ↓reduceIte]
          have hfm : f (m + (n / 2 + 2)) = (2 : ℝ)⁻¹ ^ (m + (n / 2 + 2)) := rfl
          rw [hum, hfm, zero_sub, neg_sq, ← pow_mul, mul_comm (m + (n / 2 + 2)) 2, pow_mul]
          norm_num [pow_add, mul_comm]
        have hsub : ∀ m, (u n - f) m = u n m - f m := fun _ ↦ rfl
        simp_rw [hsub] at hsplit ⊢
        rw [← hsplit, hhead, zero_add, htail, tsum_mul_left,
          tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero,
        LinearIsometry.id_apply] using (Real.continuous_sqrt.tendsto 0).comp hsq
    have hf_not_mem : f ∉ xiForm.domain := fun hfmem ↦ by
      have h1 : Summable fun _ : ℕ ↦ (1 : ℝ) := hfmem.congr fun m ↦ by
        have hfm : f m = (2 : ℝ)⁻¹ ^ m := rfl; rw [hfm, four_pow_half_pow_sq]
      exact absurd (tendsto_nhds_unique h1.tendsto_atTop_zero tendsto_const_nhds).symm one_ne_zero
    have hinf_zero : liminf (fun n ↦ (cexQseq n).eval (u n)) atTop ≤ 0 := by
      refine Filter.liminf_le_of_frequently_le' (Filter.frequently_atTop.mpr fun N ↦
        ⟨2 * N + 1, by omega, ?_⟩)
      have huN : u (2 * N + 1) = yVec (N + 1) := by
        dsimp [u]; rw [show (2 * N + 1) / 2 = N by omega]
      rw [huN, (cexQseq (2 * N + 1)).eval_coe ⟨yVec (N + 1), yVec_mem_xiDomain (N + 1)⟩,
        cexQseq_bilinear_odd]
      dsimp only [xiOddBilin, LinearMap.coe_mk, AddHom.coe_mk]
      have hy : xiBilin ⟨yVec (N + 1), yVec_mem_xiDomain (N + 1)⟩
          ⟨yVec (N + 1), yVec_mem_xiDomain (N + 1)⟩ = (N + 2 : ℝ) := by
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
          xiBilin_yVec_self (N + 1)
      rw [hy, mul_div_cancel_right₀ _ (by positivity : (N + 2 : ℝ) ≠ 0), sub_self]; rfl
    have hmoscoI := hmosco.1 u f hu_strong.tendstoWeak
    rw [xiForm.eval_of_not_mem hf_not_mem] at hmoscoI
    exact not_le_of_gt (EReal.coe_lt_top 0) (hmoscoI.trans hinf_zero)

private noncomputable def rankOneBilin (φ : L2Seq →ₗ[ℝ] ℝ) :
    (⊤ : Submodule ℝ L2Seq) →ₗ[ℝ] (⊤ : Submodule ℝ L2Seq) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ φ (u : L2Seq) * φ (v : L2Seq)
      map_add' := fun _ _ ↦ by simp only [Submodule.coe_add, map_add, mul_add]
      map_smul' := fun _ _ ↦ by
        simp only [Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' _ _ := by
    ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
      map_add, add_mul]
  map_smul' _ _ := by
    ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, RingHom.id_apply]; ring

private theorem rankOneBilin_complete (φ : L2Seq →ₗ[ℝ] ℝ) (C : ℝ)
    (hle : ∀ w : L2Seq, φ w ^ 2 ≤ C * ‖w‖ ^ 2) (u : ℕ → (⊤ : Submodule ℝ L2Seq))
    (hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ‖((u m : (⊤ : Submodule ℝ L2Seq)) : L2Seq) - (u n : L2Seq)‖ ^ 2 +
        rankOneBilin φ (u m - u n) (u m - u n) < ε) :
    ∃ u₀ : (⊤ : Submodule ℝ L2Seq),
      Tendsto (fun n ↦ (u n : L2Seq)) atTop (𝓝 (u₀ : L2Seq)) ∧
      Tendsto (fun n ↦ rankOneBilin φ (u n - u₀) (u n - u₀)) atTop (𝓝 0) := by
  have hnn : ∀ w : (⊤ : Submodule ℝ L2Seq), 0 ≤ rankOneBilin φ w w := fun _ ↦ mul_self_nonneg _
  have hL2 : CauchySeq (fun n ↦ (u n : L2Seq)) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε ^ 2) (pow_pos hε 2)
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hlt := lt_of_le_of_lt (le_add_of_nonneg_right (hnn (u p - u q))) (hN p hp q hq)
    rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ (2 : ℕ) hε.le hlt
  obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hL2
  have hzero : Tendsto (fun n ↦ C * ‖((u n - ⟨u₀, trivial⟩ : (⊤ : Submodule ℝ L2Seq)) :
      L2Seq)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [Submodule.coe_sub, zero_pow (two_ne_zero (α := ℕ)), mul_zero] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp hu₀).pow 2).const_mul C
  refine ⟨⟨u₀, trivial⟩, hu₀, squeeze_zero (fun _ ↦ hnn _) (fun n ↦ ?_) hzero⟩
  change φ _ * φ _ ≤ _; rw [← sq]; exact hle _

private noncomputable def rankOneForm (φ : L2Seq →ₗ[ℝ] ℝ) (C : ℝ)
    (hle : ∀ w : L2Seq, φ w ^ 2 ≤ C * ‖w‖ ^ 2) : ClosedQuadraticForm L2Seq where
  domain := ⊤; bilinear := rankOneBilin φ
  symm _ _ := by dsimp [rankOneBilin]; exact mul_comm _ _
  nonneg _ := by dsimp [rankOneBilin]; exact mul_self_nonneg _
  complete := rankOneBilin_complete φ C hle

private noncomputable def remarkCoord0 : L2Seq →ₗ[ℝ] ℝ where
  toFun w := w 0
  map_add' _ _ := by simp only [FunLike.coe_add, Pi.add_apply]
  map_smul' _ _ := by simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

private noncomputable def remarkCoordPair (n : ℕ) : L2Seq →ₗ[ℝ] ℝ where
  toFun w := w 0 + w (n + 1)
  map_add' _ _ := by simp only [FunLike.coe_add, Pi.add_apply]; ring
  map_smul' _ _ := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private noncomputable def remarkQ : ClosedQuadraticForm L2Seq :=
  rankOneForm remarkCoord0 1 fun w ↦ by
    change w 0 ^ 2 ≤ 1 * ‖w‖ ^ 2; simpa only [one_mul] using coord_sq_le_norm_sq w 0

private noncomputable def remarkQseq (n : ℕ) : ClosedQuadraticForm L2Seq :=
  rankOneForm (remarkCoordPair n) 4 fun w ↦ by
    change (w 0 + w (n + 1)) ^ 2 ≤ 4 * ‖w‖ ^ 2
    nlinarith [coord_sq_le_norm_sq w 0, coord_sq_le_norm_sq w (n + 1), sq_nonneg (w 0 - w (n + 1))]

/-- Explicit `ℓ²(ℕ)` counterexample demonstrating that even when `D(ξ_n) = D(ξ) = ℓ²(ℕ)` with
uniformly equivalent norms `‖u‖² ≤ ‖u‖² + ξ_n(u) ≤ 5 ‖u‖²`, `H`-weak convergence of bounded-energy
sequences does not imply `H¹`-weak convergence, and Mosco convergence fails (`f_n = e_0 - e_{n+1}`).
-/
theorem exists_kolesnikov_H_eq_H1_remark_counterexample :
    ∃ (C : HilbertConvergence (lp (fun _ : ℕ ↦ ℝ) 2) (fun _ ↦ lp (fun _ : ℕ ↦ ℝ) 2))
      (Qseq : ∀ _ : ℕ, ClosedQuadraticForm (lp (fun _ : ℕ ↦ ℝ) 2))
      (Q : ClosedQuadraticForm (lp (fun _ : ℕ ↦ ℝ) 2))
      (K : KolesnikovConvergence C Qseq Q),
      (∀ n, (Qseq n).domain = ⊤) ∧ Q.domain = ⊤ ∧
      (∀ (n : ℕ) (u : (Qseq n).FormSpace),
        ‖(u : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 ≤ ‖u‖ ^ 2 ∧
        ‖u‖ ^ 2 ≤ 5 * ‖(u : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2) ∧
      (∃ (f : ∀ _ : ℕ, lp (fun _ : ℕ ↦ ℝ) 2) (f₀ : lp (fun _ : ℕ ↦ ℝ) 2)
        (hf : ∀ n, f n ∈ (Qseq n).domain) (hf₀ : f₀ ∈ Q.domain),
        C.TendstoWeak f f₀ ∧
        (∀ n, (Qseq n).eval (f n) ≤ (0 : EReal)) ∧
        ¬ K.formSpaceHilbertConvergence.TendstoWeak
          (fun n ↦ ⟨⟨f n, hf n⟩⟩) ⟨⟨f₀, hf₀⟩⟩) ∧
      ¬ C.TendstoMoscoForm Qseq Q := by
  let K : KolesnikovConvergence cexIdC remarkQseq remarkQ :=
    { formCore := ⊤, dense_formCore := dense_univ, core_mem := fun _ ↦ trivial,
      embed_mem_domain := fun _ _ ↦ trivial,
      tendsto_eval := fun v ↦ by
        let w : L2Seq := ((v : remarkQ.FormSpace) : L2Seq)
        have h1 : ∀ n, (remarkQseq n).eval (cexIdC.embed n ⟨w, trivial⟩) =
            (((w 0 + w (n + 1)) ^ 2 : ℝ) : EReal) := fun n ↦ by
          rw [(remarkQseq n).eval_of_mem trivial]; congr 1
          change (w 0 + w (n + 1)) * (w 0 + w (n + 1)) = _; rw [sq]
        have h2 : remarkQ.eval w = ((w 0 ^ 2 : ℝ) : EReal) := by
          rw [remarkQ.eval_of_mem trivial]; congr 1; change w 0 * w 0 = _; rw [sq]
        change Tendsto (fun n ↦ (remarkQseq n).eval (cexIdC.embed n ⟨w, trivial⟩))
          atTop (𝓝 (remarkQ.eval w))
        simp_rw [h1, h2]
        exact EReal.tendsto_coe.mpr <| by
          simpa only [add_zero] using
            (tendsto_const_nhds.add (l2_coord_tendsto_zero w)).pow 2 }
  let f : ℕ → L2Seq := fun n ↦ eVec 0 - eVec (n + 1)
  let f₀ : L2Seq := eVec 0
  have hf_coord0 : ∀ n, f n 0 = 1 := fun n ↦ by
    change (eVec 0 - eVec (n + 1)) 0 = 1
    rw [FunLike.coe_sub, Pi.sub_apply, eVec_apply_self, eVec_apply_ne (Nat.succ_ne_zero n),
      sub_zero]
  have hf_coord1 : ∀ n, f n (n + 1) = -1 := fun n ↦ by
    change (eVec 0 - eVec (n + 1)) (n + 1) = -1
    rw [FunLike.coe_sub, Pi.sub_apply, eVec_apply_ne (Nat.succ_ne_zero n).symm, eVec_apply_self,
      zero_sub]
  have hf_weak : cexIdC.TendstoWeak f f₀ := by
    dsimp only [cexIdC]; rw [HilbertConvergence.ofLinearIsometry_tendstoWeak_iff]
    refine ⟨⟨2, fun n ↦ (norm_sub_le (eVec 0) (eVec (n + 1))).trans_eq
      (by rw [norm_eVec, norm_eVec]; norm_num)⟩, fun v ↦ ?_⟩
    have heq : ∀ n, ⟪f n, (LinearIsometry.id : L2Seq →ₗᵢ[ℝ] L2Seq) v⟫_ℝ = v 0 - v (n + 1) :=
      fun n ↦ by simp only [f, LinearIsometry.id_apply, inner_sub_left, inner_eVec_left]
    have hlim0 : ⟪f₀, v⟫_ℝ = v 0 := by simp only [f₀, inner_eVec_left]
    simp_rw [heq, hlim0]
    simpa only [sub_zero] using tendsto_const_nhds.sub (l2_coord_tendsto_zero v)
  have hf_eval : ∀ n, (remarkQseq n).eval (f n) = 0 := fun n ↦ by
    rw [(remarkQseq n).eval_of_mem trivial]
    have hbil : (remarkQseq n).bilinear ⟨f n, trivial⟩ ⟨f n, trivial⟩ = 0 := by
      change (f n 0 + f n (n + 1)) * (f n 0 + f n (n + 1)) = 0
      rw [hf_coord0 n, hf_coord1 n]; ring
    rw [hbil]; rfl
  refine ⟨cexIdC, remarkQseq, remarkQ, K, fun _ ↦ rfl, rfl, fun n u ↦ ?_, ?_, fun hmosco ↦ ?_⟩
  · rw [ClosedQuadraticForm.FormSpace.norm_sq_eq]
    have hbil : (remarkQseq n).bilinear u.val u.val =
        ((u : L2Seq) 0 + (u : L2Seq) (n + 1)) ^ 2 := by
      change ((u : L2Seq) 0 + (u : L2Seq) (n + 1)) * ((u : L2Seq) 0 + (u : L2Seq) (n + 1)) = _
      ring
    rw [hbil]
    exact ⟨le_add_of_nonneg_right (sq_nonneg _), by
      nlinarith [coord_sq_le_norm_sq (u : L2Seq) 0, coord_sq_le_norm_sq (u : L2Seq) (n + 1),
        sq_nonneg ((u : L2Seq) 0 - (u : L2Seq) (n + 1))]⟩
  · refine ⟨f, f₀, fun _ ↦ trivial, trivial, hf_weak, fun n ↦ (hf_eval n).le, fun hH1 ↦ ?_⟩
    let v₀ : K.formCore := ⟨⟨⟨f₀, trivial⟩⟩, trivial⟩
    have htest := hH1.tendsto_inner_embed v₀
    have hlhs : ∀ n, ⟪(⟨⟨f n, trivial⟩⟩ : (remarkQseq n).FormSpace),
        K.formSpaceHilbertConvergence.embed n v₀⟫_ℝ = 1 := fun n ↦ by
      rw [ClosedQuadraticForm.FormSpace.inner_def]
      change ⟪f n, f₀⟫_ℝ + (f n 0 + f n (n + 1)) * (f₀ 0 + f₀ (n + 1)) = 1
      have hH : ⟪f n, f₀⟫_ℝ = 1 := by
        simp only [f, f₀, inner_sub_left, inner_eVec_left, eVec_apply_self]
        rw [eVec_apply_ne (Nat.succ_ne_zero n).symm, sub_zero]
      rw [hH, hf_coord0 n, hf_coord1 n]; ring
    have hrhs : ⟪(⟨⟨f₀, trivial⟩⟩ : remarkQ.FormSpace), (v₀ : remarkQ.FormSpace)⟫_ℝ = 2 := by
      rw [ClosedQuadraticForm.FormSpace.inner_def]
      change ⟪f₀, f₀⟫_ℝ + f₀ 0 * f₀ 0 = 2
      simp only [f₀, inner_eVec_left, eVec_apply_self]; ring
    simp_rw [hlhs, hrhs] at htest
    have h21 : (2 : ℝ) = 1 := tendsto_nhds_unique htest tendsto_const_nhds
    norm_num at h21
  · have hmoscoI := hmosco.1 f f₀ hf_weak
    have heval0 : remarkQ.eval f₀ = (1 : EReal) := by
      rw [remarkQ.eval_of_mem trivial]; congr 1
      change f₀ 0 * f₀ 0 = 1; simp only [f₀, eVec_apply_self, mul_one]
    simp_rw [hf_eval, liminf_const, heval0] at hmoscoI
    exact not_le_of_gt (EReal.coe_lt_coe_iff.mpr (by norm_num : (0 : ℝ) < 1)) hmoscoI

end Counterexamples

end Variational
