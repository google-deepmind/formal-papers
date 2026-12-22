module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.SetTheory.Cardinal.Ordinal
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Cardinal-Bounded Norm-One Projections on Weakly Compactly Generated Spaces

This module constructs the Amir–Lindenstrauss cardinal-bounded norm-$1$ projections on weakly
compactly generated (WCG) real Banach spaces in an arbitrary universe $u$. Given a weakly compact
subset $K \subseteq E$ whose $\mathbb{R}$-linear span is norm-dense in $E$, an infinite cardinal
$\lambda \ge \aleph_0$, and prescribed subsets $A_0 \subseteq E$ and $B_0 \subseteq E^*$ of
cardinality at most $\lambda$, a countable closure procedure over $\mathbb{Q}$-spans, finite weak
nets in $K$, and Hahn–Banach norming functionals constructs a norm-$1$ continuous linear
projection $P: E \to E$ whose range contains $A_0$, has density at most $\lambda$, satisfies
$f \circ P = f$ for every $f \in B_0$, and preserves $K$ via $P(K) \subseteq K$.

## Main declarations

- `WeakSpace.cardinalMk_span_rat_le`: cardinality bound on the $\mathbb{Q}$-linear span of a
  subset.
- `WeakSpace.closure_rat_submodule_eq_topologicalClosure`: the norm closure of a
  $\mathbb{Q}$-submodule in a real normed space equals the closed $\mathbb{R}$-linear span.
- `WeakSpace.isCompact_toWeakSpace_inter_closed_submodule`: the intersection of a weakly compact
  set with a norm-closed linear subspace is weakly compact.
- `WeakSpace.exists_norm_one_proj_of_norm_le_add`: geometric direct-sum and norm-$1$ projection
  criterion from norm-closed subspaces satisfying $\|m\| \le \|m + z\|$ and $K$-decomposition.
- `WeakSpace.exists_norm_one_proj_of_isCompact`: cardinal-$\lambda$ norm-$1$ projection theorem
  on weakly compactly generated real Banach spaces.
- `WeakSpace.finTwo_closedBall_isCompact_and_wcg`, `WeakSpace.finTwo_closedBall_norm_one_proj`:
  finite-dimensional witnesses on `Fin 2 → ℝ`.

## Source correspondence

- `WeakSpace.cardinalMk_span_rat_le`,
  `WeakSpace.closure_rat_submodule_eq_topologicalClosure`.
-
  `WeakSpace.isCompact_toWeakSpace_inter_closed_submodule`,
  `WeakSpace.exists_norm_one_proj_of_norm_le_add`.
- `WeakSpace.exists_norm_one_proj_of_isCompact`.
- `WeakSpace.finTwo_closedBall_isCompact_and_wcg`,
  `WeakSpace.finTwo_closedBall_norm_one_proj`.
- Literature: D. Amir and J. Lindenstrauss, *The structure of weakly compact sets in Banach
  spaces*, Ann. of Math. (2) **88** (1968), 35–46.

## References

* Oleksandr Maslyuchenko, Vadym Myronyk, Roman Ivasiuk, *Compact subspaces of the space of
  separately continuous functions with the cross-uniform topology*, arXiv:2406.05705 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Cardinal Filter Metric Set Topology

namespace WeakSpace

universe u

/-! ### Cardinality, weak-closure, and geometric norm-one projection lemmas -/

/-- The $\mathbb{Q}$-linear span of a subset $s \subseteq E$ has cardinality at most any
infinite cardinal bounding $\#s$. -/
theorem cardinalMk_span_rat_le {E : Type u} [AddCommGroup E] [Module ℚ E] {s : Set E}
    {c : Cardinal.{u}} (hc : Cardinal.aleph0 ≤ c) (hs : #s ≤ c) :
    #(Submodule.span ℚ s : Set E) ≤ c := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp only [Submodule.span_empty, Submodule.bot_coe, mk_singleton]
    exact Cardinal.one_le_aleph0.trans hc
  · have : Nonempty ↥s := hsne.to_subtype
    let φ : (↥s →₀ ℚ) → Submodule.span ℚ s := fun f ↦
      ⟨Finsupp.linearCombination ℚ ((↑) : s → E) f, by
        rw [Finsupp.linearCombination_apply]
        exact Submodule.sum_mem _ fun a _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span a.property)⟩
    have hsurj : Function.Surjective φ := by
      rintro ⟨x, hx⟩
      rw [Submodule.mem_span_set] at hx
      obtain ⟨f, hf, rfl⟩ := hx
      refine ⟨Finsupp.subtypeDomain (· ∈ s) f, Subtype.ext ?_⟩
      simp only [φ, Finsupp.linearCombination_apply]
      exact Finsupp.sum_subtypeDomain_index (h := fun mi r ↦ r • mi) hf
    refine (Cardinal.mk_le_of_surjective hsurj).trans ?_
    have hq : Cardinal.lift.{u, 0} #ℚ = Cardinal.aleph0.{u} := by
      refine le_antisymm ?_ ?_
      · rw [Cardinal.lift_le_aleph0]
        exact Cardinal.mk_le_aleph0
      · rw [← Cardinal.lift_aleph0.{u, 0}, Cardinal.lift_le]
        exact Cardinal.aleph0_le_mk ℚ
    rw [Cardinal.mk_finsupp_lift_of_infinite', Cardinal.lift_id'.{0, u}, hq]
    exact max_le hs hc

/-- The norm closure of a $\mathbb{Q}$-submodule in a real normed space coincides with the
topological closure of its $\mathbb{R}$-linear span. -/
theorem closure_rat_submodule_eq_topologicalClosure {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℚ E] (A : Submodule ℚ E) :
    closure (A : Set E) = ((Submodule.span ℝ (A : Set E)).topologicalClosure : Set E) := by
  refine le_antisymm ?_ ?_
  · exact closure_minimal (Submodule.subset_span.trans (Submodule.le_topologicalClosure _))
      (Submodule.isClosed_topologicalClosure _)
  · let M : Submodule ℝ E :=
      { carrier := closure (A : Set E)
        zero_mem' := subset_closure A.zero_mem
        add_mem' := fun {x y} hx hy ↦ by
          refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
          obtain ⟨a, haA, hxa⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
          obtain ⟨b, hbA, hyb⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
          refine ⟨a + b, A.add_mem haA hbA, ?_⟩
          rw [dist_eq_norm] at hxa hyb ⊢
          calc ‖x + y - (a + b)‖ = ‖(x - a) + (y - b)‖ := by abel_nf
            _ ≤ ‖x - a‖ + ‖y - b‖ := norm_add_le _ _
            _ < ε / 2 + ε / 2 := add_lt_add hxa hyb
            _ = ε := add_halves ε
        smul_mem' := fun r x hx ↦ by
          refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
          have hq : ∃ q : ℚ, |(q : ℝ) - r| * (‖x‖ + 1) < ε / 2 := by
            have hpos : 0 < ε / (2 * (‖x‖ + 1)) := by positivity
            obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_self r hpos)
            refine ⟨q, ?_⟩
            have hlt : |(q : ℝ) - r| < ε / (2 * (‖x‖ + 1)) := by
              rw [abs_sub_lt_iff]
              exact ⟨by linarith, by linarith⟩
            calc |(q : ℝ) - r| * (‖x‖ + 1)
                < (ε / (2 * (‖x‖ + 1))) * (‖x‖ + 1) := by gcongr
              _ = ε / 2 := by field_simp
          obtain ⟨q, hq⟩ := hq
          have hδ : 0 < ε / (2 * (|(q : ℝ)| + 1)) := by positivity
          obtain ⟨a, haA, hxa⟩ := Metric.mem_closure_iff.mp hx _ hδ
          refine ⟨q • a, A.smul_mem q haA, ?_⟩
          have hq_smul : (q : ℝ) • a = q • a :=
            (ratCast_smul_eq ℝ ℚ q a).trans (by rw [Rat.cast_id])
          rw [dist_eq_norm, ← hq_smul]
          calc ‖r • x - (q : ℝ) • a‖
              = ‖(r - (q : ℝ)) • x + (q : ℝ) • (x - a)‖ := by
                congr 1; rw [sub_smul, smul_sub]; abel
            _ ≤ ‖(r - (q : ℝ)) • x‖ + ‖(q : ℝ) • (x - a)‖ := norm_add_le _ _
            _ = |r - (q : ℝ)| * ‖x‖ + |(q : ℝ)| * ‖x - a‖ := by
                simp only [norm_smul, Real.norm_eq_abs]
            _ ≤ |(q : ℝ) - r| * (‖x‖ + 1) + (|(q : ℝ)| + 1) * dist x a := by
                rw [abs_sub_comm, dist_eq_norm]
                gcongr <;> linarith [abs_nonneg (q : ℝ), norm_nonneg x]
            _ < ε / 2 + (|(q : ℝ)| + 1) * (ε / (2 * (|(q : ℝ)| + 1))) := by gcongr
            _ = ε := by field_simp; ring }
    have hle : Submodule.span ℝ (A : Set E) ≤ M := Submodule.span_le.mpr subset_closure
    exact Submodule.topologicalClosure_minimal (s := Submodule.span ℝ (A : Set E)) (t := M) hle
      (show IsClosed (M : Set E) from isClosed_closure)

private lemma card_finset_coe_le {α : Type u} {s : Set α} {c : Cardinal.{u}}
    (hc : Cardinal.aleph0 ≤ c) (hs : #s ≤ c) : #(Finset ↥s) ≤ c := by
  classical
  rcases finite_or_infinite ↥s with _ | _
  · exact (mk_lt_aleph0 _).le.trans hc
  · rw [Cardinal.mk_finset_of_infinite]; exact hs

private lemma card_iUnion_nat_le {α : Type u} (f : ℕ → Set α) {lam : Cardinal.{u}}
    (hlam : Cardinal.aleph0 ≤ lam) (hf : ∀ k, #(f k) ≤ lam) : #(⋃ k, f k) ≤ lam := by
  have hle := Cardinal.mk_iUnion_le_lift f
  rw [Cardinal.lift_uzero, Cardinal.mk_denumerable ℕ, Cardinal.lift_aleph0] at hle
  refine hle.trans ((mul_le_mul' hlam (ciSup_le' fun k ↦ ?_)).trans_eq (Cardinal.mul_eq_self hlam))
  rw [Cardinal.lift_uzero]; exact hf k

/-- The intersection of a weakly compact subset $K \subseteq E$ of a real normed space with a
norm-closed $\mathbb{R}$-linear subspace $M \le E$ is weakly compact. -/
theorem isCompact_toWeakSpace_inter_closed_submodule {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsCompact (toWeakSpace ℝ E '' K)) (M : Submodule ℝ E) (hM : IsClosed (M : Set E)) :
    IsCompact (toWeakSpace ℝ E '' (K ∩ (M : Set E))) := by
  rw [Set.image_inter (toWeakSpace ℝ E).injective]
  have hMweak : IsClosed (toWeakSpace ℝ E '' (M : Set E)) := by
    have hcl := M.convex.toWeakSpace_closure ℝ
    rw [hM.closure_eq] at hcl
    rw [hcl]
    exact isClosed_closure
  exact hK.inter_right hMweak

/-- Geometric norm-$1$ projection criterion: in a real Banach space $E$ with
$\overline{\mathrm{span}_{\mathbb{R}}(K)} = E$, if $M, N \le E$ are norm-closed subspaces such
that $\|m\| \le \|m + z\|$ for all $m \in M$ and $z \in N$, and every $x \in K$ admits
$y \in K \cap M$ with $x - y \in N$, then $E = M \oplus N$ and the linear projection $P$ onto $M$
along $N$ is continuous with $\|P\| \le 1$, $P \circ P = P$, $\mathrm{range}\,P = M$,
$\ker P = N$, and $P(K) \subseteq K$. -/
theorem exists_norm_one_proj_of_norm_le_add {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hspan : closure (Submodule.span ℝ K : Set E) = Set.univ)
    (M N : Submodule ℝ E) (hM : IsClosed (M : Set E)) (hN : IsClosed (N : Set E))
    (hnorm : ∀ m ∈ M, ∀ z ∈ N, ‖m‖ ≤ ‖m + z‖)
    (hK_cov : ∀ x ∈ K, ∃ y ∈ K, y ∈ M ∧ x - y ∈ N) :
    ∃ P : E →L[ℝ] E, P.comp P = P ∧ ‖P‖ ≤ 1 ∧
      Set.range P = (M : Set E) ∧ LinearMap.ker P.toLinearMap = N ∧ P '' K ⊆ K := by
  have hdisj : Disjoint M N := by
    rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    exact ⟨fun ⟨hxM, hxN⟩ ↦ by simpa using hnorm x hxM (-x) (N.neg_mem hxN),
      fun h ↦ by subst h; exact ⟨M.zero_mem, N.zero_mem⟩⟩
  have hsup_closed : IsClosed ((M ⊔ N : Submodule ℝ E) : Set E) := by
    refine IsSeqClosed.isClosed fun u u₀ hu hlim ↦ ?_
    choose m hm z hz huv using fun n ↦ Submodule.mem_sup.mp (hu n)
    have hcauchy : CauchySeq m := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
      refine ⟨N₀, fun i hi j hj ↦ ?_⟩
      have heq : (m i - m j) + (z i - z j) = u i - u j := by rw [← huv i, ← huv j]; abel
      have hsub : ‖m i - m j‖ ≤ ‖u i - u j‖ := by
        simpa only [heq] using hnorm _ (M.sub_mem (hm i) (hm j)) _ (N.sub_mem (hz i) (hz j))
      rw [dist_eq_norm]
      exact hsub.trans_lt (by simpa [dist_eq_norm] using hN₀ i hi j hj)
    obtain ⟨m₀, hm₀lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hm₀ : m₀ ∈ M := hM.mem_of_tendsto hm₀lim (Filter.Eventually.of_forall hm)
    have hzlim : Tendsto z atTop (𝓝 (u₀ - m₀)) :=
      (show z = fun n ↦ u n - m n from funext fun n ↦ by rw [← huv n]; abel) ▸
        hlim.sub hm₀lim
    have hz₀ : u₀ - m₀ ∈ N := hN.mem_of_tendsto hzlim (Filter.Eventually.of_forall hz)
    exact (show u₀ = m₀ + (u₀ - m₀) by abel) ▸ Submodule.add_mem_sup hm₀ hz₀
  have hK_sub : K ⊆ ((M ⊔ N : Submodule ℝ E) : Set E) := fun x hx ↦ by
    obtain ⟨y, -, hyM, hxyN⟩ := hK_cov x hx
    exact (show x = y + (x - y) by abel) ▸ Submodule.add_mem_sup hyM hxyN
  have htop : M ⊔ N = ⊤ := eq_top_iff.mpr fun x _ ↦
    closure_minimal (Submodule.span_le.mpr hK_sub) hsup_closed (hspan.symm ▸ Set.mem_univ x)
  have hcompl : IsCompl M N := ⟨hdisj, codisjoint_iff.mpr htop⟩
  let P₀ : E →ₗ[ℝ] E := M.projection N hcompl
  have hP₀_bound : ∀ x : E, ‖P₀ x‖ ≤ 1 * ‖x‖ := fun x ↦ by
    rw [one_mul]
    have hle := hnorm _ (Submodule.projection_apply_mem hcompl x) _
      (Submodule.sub_projection_mem hcompl x)
    have heq : M.projection N hcompl x + (x - M.projection N hcompl x) = x := by abel
    simpa only [heq] using hle
  let P : E →L[ℝ] E := P₀.mkContinuous 1 hP₀_bound
  refine ⟨P, ?_, LinearMap.mkContinuous_norm_le P₀ zero_le_one hP₀_bound,
    congrArg SetLike.coe (Submodule.range_projection hcompl), Submodule.ker_projection hcompl, ?_⟩
  · ext x
    exact Submodule.projection_apply_left hcompl ⟨P₀ x, Submodule.projection_apply_mem hcompl x⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hyK, hyM, hxyN⟩ := hK_cov x hx
    have hPy : P₀ y = y := Submodule.projection_apply_of_mem_left hcompl hyM
    have hPxy : P₀ (x - y) = 0 := Submodule.projection_apply_of_mem_right hcompl hxyN
    have : P x = y := by
      change P₀ x = y
      calc P₀ x = P₀ (y + (x - y)) := by abel_nf
        _ = P₀ y + P₀ (x - y) := P₀.map_add _ _
        _ = y := by rw [hPy, hPxy, add_zero]
    rwa [this]

private lemma finite_approx_weak_of_isCompact {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsCompact (toWeakSpace ℝ E '' K)) (F : Finset (StrongDual ℝ E)) (n : ℕ) :
    ∃ S : Finset E, (S : Set E) ⊆ K ∧
      ∀ x ∈ K, ∃ y ∈ S, ∀ f ∈ F, |f x - f y| < 1 / ((n : ℝ) + 1) := by
  classical
  let φ : WeakSpace ℝ E → (↥F → ℝ) := fun w f ↦ f.val ((toWeakSpace ℝ E).symm w)
  have hcomp : IsCompact (φ '' (toWeakSpace ℝ E '' K)) := hK.image
    (continuous_pi fun f ↦ LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) f.val)
  obtain ⟨t, htsub, htfin, htcov⟩ := Metric.finite_approx_of_totallyBounded hcomp.totallyBounded
    (1 / ((n : ℝ) + 1)) (by positivity)
  have hpre : ∀ u : ↥t, ∃ y ∈ K, φ (toWeakSpace ℝ E y) = u.val := fun u ↦ by
    obtain ⟨_, ⟨y, hyK, rfl⟩, hwu⟩ := htsub u.property; exact ⟨y, hyK, hwu⟩
  choose g hgK hgφ using hpre
  let S : Finset E :=
    htfin.toFinset.attach.image (fun u ↦ g ⟨u.val, htfin.mem_toFinset.mp u.property⟩)
  refine ⟨S, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
      Subtype.exists] at hy
    obtain ⟨_, _, rfl⟩ := hy; exact hgK _
  · obtain ⟨u, hu, hball⟩ := Set.mem_iUnion₂.mp
      (htcov (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hx)))
    refine ⟨g ⟨u, hu⟩, Finset.mem_image.mpr ⟨⟨u, htfin.mem_toFinset.mpr hu⟩,
      Finset.mem_attach _ _, rfl⟩, fun f hf ↦ ?_⟩
    have hcoord := (dist_le_pi_dist _ _ ⟨f, hf⟩).trans_lt (Metric.mem_ball.mp hball)
    have hval : u ⟨f, hf⟩ = f (g ⟨u, hu⟩) := by
      simpa [φ] using (congrFun (hgφ ⟨u, hu⟩) ⟨f, hf⟩).symm
    rw [hval] at hcoord
    simpa only [φ, Real.dist_eq, LinearEquiv.symm_apply_apply] using hcoord

/-! ### Cardinal-$\lambda$ norm-one projection theorem -/

/-- **Cardinal-$\lambda$ norm-$1$ projection theorem** (Amir–Lindenstrauss): given a weakly compact
subset $K$ of a real Banach space $E$ with $\overline{\mathrm{span}_{\mathbb{R}}(K)} = E$, an
infinite cardinal $\lambda \ge \aleph_0$, and subsets $A_0 \subseteq E$ and $B_0 \subseteq E^*$ of
cardinality at most $\lambda$, there exists a norm-$1$ continuous linear projection $P : E \to E$
whose range contains $A_0$ and has density at most $\lambda$, satisfying $f \circ P = f$ for all
$f \in B_0$ and $P(K) \subseteq K$. -/
theorem exists_norm_one_proj_of_isCompact {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact (toWeakSpace ℝ E '' K))
    (hspan : closure (Submodule.span ℝ K : Set E) = Set.univ)
    {lam : Cardinal.{u}} (hlam : Cardinal.aleph0 ≤ lam)
    {A₀ : Set E} (hA₀ : #A₀ ≤ lam)
    {B₀ : Set (StrongDual ℝ E)} (hB₀ : #B₀ ≤ lam) :
    ∃ P : E →L[ℝ] E, P.comp P = P ∧ ‖P‖ ≤ 1 ∧ A₀ ⊆ Set.range P ∧
      (∀ f ∈ B₀, f.comp P = f) ∧ P '' K ⊆ K ∧
      ∃ D : Set E, D ⊆ Set.range P ∧ Set.range P ⊆ closure D ∧ #D ≤ lam := by
  classical
  let : Module ℚ E := Module.compHom E (algebraMap ℚ ℝ)
  let net : Finset (StrongDual ℝ E) → ℕ → Finset E := fun F n ↦
    Classical.choose (finite_approx_weak_of_isCompact hK F n)
  have hnet_sub (F : Finset (StrongDual ℝ E)) (n : ℕ) : (net F n : Set E) ⊆ K :=
    (Classical.choose_spec (finite_approx_weak_of_isCompact hK F n)).1
  have hnet_approx (F : Finset (StrongDual ℝ E)) (n : ℕ) :
      ∀ x ∈ K, ∃ y ∈ net F n, ∀ f ∈ F, |f x - f y| < 1 / ((n : ℝ) + 1) :=
    (Classical.choose_spec (finite_approx_weak_of_isCompact hK F n)).2
  let normDual : E → StrongDual ℝ E := fun a ↦ Classical.choose (exists_dual_vector'' ℝ a)
  let State := {p : Set E × Set (StrongDual ℝ E) // #p.1 ≤ lam ∧ #p.2 ≤ lam}
  let step : State → State := fun st ↦
    let Cset : Set E := ⋃ p : Finset ↥st.val.2 × ℕ, (net (p.1.image Subtype.val) p.2 : Set E)
    have hCcard : #Cset ≤ lam := by
      have hidx : #(Finset ↥st.val.2 × ℕ) ≤ lam := by
        rw [Cardinal.mk_prod, Cardinal.mk_denumerable ℕ, Cardinal.lift_aleph0, Cardinal.lift_uzero]
        exact (mul_le_mul' (card_finset_coe_le hlam st.property.2) hlam).trans_eq
          (Cardinal.mul_eq_self hlam)
      exact (Cardinal.mk_iUnion_le _).trans ((mul_le_mul' hidx (ciSup_le' fun _ ↦
        (Cardinal.mk_lt_aleph0 _).le.trans hlam)).trans_eq (Cardinal.mul_eq_self hlam))
    let A' : Set E := (Submodule.span ℚ (st.val.1 ∪ Cset) : Set E)
    have hA'card : #A' ≤ lam := cardinalMk_span_rat_le hlam
      (((Cardinal.mk_union_le _ _).trans (add_le_add st.property.1 hCcard)).trans_eq
        (Cardinal.add_eq_self hlam))
    let B' : Set (StrongDual ℝ E) := st.val.2 ∪ normDual '' A'
    have hB'card : #B' ≤ lam := ((Cardinal.mk_union_le _ _).trans
      (add_le_add st.property.2 (Cardinal.mk_image_le.trans hA'card))).trans_eq
      (Cardinal.add_eq_self hlam)
    ⟨(A', B'), hA'card, hB'card⟩
  let seq : ℕ → State := Nat.rec ⟨(A₀, B₀), hA₀, hB₀⟩ (fun _ st ↦ step st)
  have hA_mono : Monotone (fun k ↦ (seq k).val.1) :=
    monotone_nat_of_le_succ fun k ↦ Set.subset_union_left.trans Submodule.subset_span
  have hB_mono : Monotone (fun k ↦ (seq k).val.2) :=
    monotone_nat_of_le_succ fun k ↦ Set.subset_union_left
  let A_sub : ℕ → Submodule ℚ E := fun k ↦
    Submodule.span ℚ ((seq k).val.1 ∪ ⋃ p : Finset ↥(seq k).val.2 × ℕ,
      (net (p.1.image Subtype.val) p.2 : Set E))
  have hA_succ (k : ℕ) : (A_sub k : Set E) = (seq (k + 1)).val.1 := rfl
  have hA_sub_mono : Monotone A_sub := fun i j hij x hx ↦ by
    change x ∈ (A_sub j : Set E); rw [hA_succ j]
    refine hA_mono (Nat.add_le_add_right hij 1) ?_
    dsimp only; rw [← hA_succ i]; exact hx
  let A_mod : Submodule ℚ E := ⨆ k : ℕ, A_sub k
  let A : Set E := (A_mod : Set E)
  let B : Set (StrongDual ℝ E) := ⋃ k : ℕ, (seq k).val.2
  have hA_eq : A = ⋃ k : ℕ, (seq k).val.1 := by
    change (A_mod : Set E) = _
    rw [Submodule.coe_iSup_of_directed _ hA_sub_mono.directed_le]
    refine le_antisymm (Set.iUnion_subset fun k x hx ↦ ?_) (Set.iUnion_subset fun k x hx ↦ ?_)
    · rw [hA_succ k] at hx; exact Set.mem_iUnion.mpr ⟨k + 1, hx⟩
    · have hx' : x ∈ (A_sub k : Set E) := by
        simpa only [hA_succ k] using hA_mono (Nat.le_succ k) hx
      exact Set.mem_iUnion.mpr ⟨k, hx'⟩
  have hA_card : #A ≤ lam := hA_eq ▸ card_iUnion_nat_le (fun k ↦ (seq k).val.1) hlam
    fun k ↦ (seq k).property.1
  let M : Submodule ℝ E := (Submodule.span ℝ A).topologicalClosure
  let N : Submodule ℝ E := ⨅ f : ↥B, LinearMap.ker f.val.toLinearMap
  have hM_eq : (M : Set E) = closure A := (closure_rat_submodule_eq_topologicalClosure A_mod).symm
  have hM_closed : IsClosed (M : Set E) := Submodule.isClosed_topologicalClosure _
  have hN_closed : IsClosed (N : Set E) := by
    rw [Submodule.coe_iInf]; exact isClosed_iInter fun f ↦ f.val.isClosed_ker
  have hnorm_le : ∀ m ∈ M, ∀ z ∈ N, ‖m‖ ≤ ‖m + z‖ := fun m hm z hz ↦ by
    have hz_eval : ∀ f ∈ B, f z = 0 := fun f hf ↦ by
      simpa using (Submodule.mem_iInf _).mp hz ⟨f, hf⟩
    have hA_bound : A ⊆ {u : E | ‖u‖ ≤ ‖u + z‖} := fun a ha ↦ by
      rw [hA_eq, Set.mem_iUnion] at ha
      obtain ⟨k, hk⟩ := ha
      have hgaB : normDual a ∈ B :=
        Set.mem_iUnion.mpr ⟨k + 1, Or.inr (Set.mem_image_of_mem _ (hA_mono (Nat.le_succ k) hk))⟩
      have hspec := Classical.choose_spec (exists_dual_vector'' ℝ a)
      calc ‖a‖ = normDual a a := hspec.2.symm
        _ = normDual a (a + z) := by rw [map_add, hz_eval _ hgaB, add_zero]
        _ ≤ ‖normDual a (a + z)‖ := Real.le_norm_self _
        _ ≤ ‖normDual a‖ * ‖a + z‖ := (normDual a).le_opNorm _
        _ ≤ 1 * ‖a + z‖ := by gcongr; exact hspec.1
        _ = ‖a + z‖ := one_mul _
    exact closure_minimal hA_bound
      (isClosed_le continuous_norm (continuous_id.add continuous_const).norm) (hM_eq ▸ hm)
  have hK_cov : ∀ x ∈ K, ∃ y ∈ K, y ∈ M ∧ x - y ∈ N := fun x hxK ↦ by
    let s : Set (WeakSpace ℝ E) := toWeakSpace ℝ E '' (K ∩ (M : Set E))
    have hs : IsCompact s := isCompact_toWeakSpace_inter_closed_submodule hK M hM_closed
    let C : ↥B → Set (WeakSpace ℝ E) := fun f ↦ {w | f.val ((toWeakSpace ℝ E).symm w) = f.val x}
    have hC_closed : ∀ f : ↥B, IsClosed (C f) := fun f ↦
      isClosed_singleton.preimage (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) f.val)
    have hFIP : ∀ F : Finset ↥B, (s ∩ ⋂ f ∈ F, C f).Nonempty := fun F ↦ by
      have hk_ex : ∃ k : ℕ, ∀ f ∈ F, f.val ∈ (seq k).val.2 := by
        induction F using Finset.induction_on with
        | empty => exact ⟨0, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
        | @insert f F' _ ih =>
          obtain ⟨k₁, hk₁⟩ := ih
          obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp f.property
          refine ⟨max k₁ k₂, fun g hg ↦ ?_⟩
          rcases Finset.mem_insert.mp hg with rfl | hg'
          · exact hB_mono (le_max_right _ _) hk₂
          · exact hB_mono (le_max_left _ _) (hk₁ g hg')
      obtain ⟨k, hk⟩ := hk_ex
      let Fk : Finset ↥(seq k).val.2 := F.attach.image fun f ↦ ⟨f.val.val, hk f.val f.property⟩
      have hseq_y : ∀ n : ℕ, ∃ y ∈ K ∩ (M : Set E),
          ∀ f ∈ F, |f.val x - f.val y| < 1 / ((n : ℝ) + 1) := fun n ↦ by
        obtain ⟨y, hy_net, hy_app⟩ := hnet_approx (Fk.image Subtype.val) n x hxK
        have hyA : y ∈ A := hA_eq ▸ Set.mem_iUnion.mpr ⟨k + 1, Submodule.subset_span (Or.inr
          (Set.mem_iUnion.mpr ⟨(Fk, n), hy_net⟩))⟩
        refine ⟨y, ⟨hnet_sub _ n hy_net, hM_eq ▸ subset_closure hyA⟩, fun f hf ↦ hy_app f.val ?_⟩
        exact Finset.mem_image.mpr ⟨⟨f.val, hk f hf⟩,
          Finset.mem_image_of_mem _ (Finset.mem_attach F ⟨f, hf⟩), rfl⟩
      choose y hyKM hy_app using hseq_y
      obtain ⟨_, ⟨y₀, hy₀KM, rfl⟩, σ, hσ, hlim⟩ :=
        TauCeti.isSeqCompact_toWeakSpace_of_isCompact hs
          (x := fun n ↦ toWeakSpace ℝ E (y n)) (fun n ↦ Set.mem_image_of_mem _ (hyKM n))
      refine ⟨toWeakSpace ℝ E y₀, Set.mem_image_of_mem _ hy₀KM,
        Set.mem_iInter₂.mpr fun f hf ↦ ?_⟩
      have hweak_lim : Tendsto (fun m ↦ f.val (y (σ m))) atTop (𝓝 (f.val y₀)) :=
        ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) f.val).tendsto
          (toWeakSpace ℝ E y₀)).comp hlim
      have hnorm_lim : Tendsto (fun m ↦ f.val (y (σ m))) atTop (𝓝 (f.val x)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop)
        simpa [Real.norm_eq_abs, abs_sub_comm] using (hy_app (σ m) f hf).le
      exact tendsto_nhds_unique hweak_lim hnorm_lim
    obtain ⟨w, hw_s, hw_inter⟩ := hs.inter_iInter_nonempty C hC_closed hFIP
    obtain ⟨y, ⟨hyK, hyM⟩, rfl⟩ := hw_s
    refine ⟨y, hyK, hyM, (Submodule.mem_iInf _).mpr fun f ↦ ?_⟩
    simpa [C, sub_eq_zero] using (Set.mem_iInter.mp hw_inter f).symm
  obtain ⟨P, hPP, hPnorm, hPrange, hPker, hPK⟩ :=
    exists_norm_one_proj_of_norm_le_add hspan M N hM_closed hN_closed hnorm_le hK_cov
  refine ⟨P, hPP, hPnorm, ?_, ?_, hPK, A, ?_, ?_, hA_card⟩
  · exact (Set.subset_iUnion (fun k ↦ (seq k).val.1) 0).trans
      (by rw [← hA_eq, hPrange]; exact hM_eq ▸ subset_closure)
  · intro f hfB₀
    ext x
    have hsub : x - P x ∈ N := by
      rw [← hPker]
      simp [LinearMap.mem_ker, ← ContinuousLinearMap.comp_apply, hPP]
    have hker : f (x - P x) = 0 := by
      simpa using (Submodule.mem_iInf _).mp hsub ⟨f, Set.mem_iUnion.mpr ⟨0, hfB₀⟩⟩
    exact (sub_eq_zero.mp (by simpa [map_sub] using hker)).symm
  · rw [hPrange]; exact hM_eq ▸ subset_closure
  · rw [hPrange, hM_eq]

/-! ### Finite-dimensional witnesses on `Fin 2 → ℝ` -/

/-- Positive finite-dimensional witness: the closed unit ball in `Fin 2 → ℝ` is weakly compact,
contains `0`, and spans a dense subspace equal to the whole space. -/
theorem finTwo_closedBall_isCompact_and_wcg :
    IsCompact (toWeakSpace ℝ (Fin 2 → ℝ) '' Metric.closedBall (0 : Fin 2 → ℝ) 1) ∧
    (0 : Fin 2 → ℝ) ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1 ∧
    closure (Submodule.span ℝ (Metric.closedBall (0 : Fin 2 → ℝ) 1) : Set (Fin 2 → ℝ)) =
      Set.univ := by
  refine ⟨(isCompact_closedBall (0 : Fin 2 → ℝ) 1).image
    (toWeakSpaceCLM ℝ (Fin 2 → ℝ)).continuous, mem_closedBall_self zero_le_one, ?_⟩
  rw [eq_univ_iff_forall]
  intro x
  refine subset_closure ?_
  have hx : ((‖x‖ + 1)⁻¹ : ℝ) • x ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (‖x‖ + 1)⁻¹ * ‖x‖ ≤ (‖x‖ + 1)⁻¹ * (‖x‖ + 1) := by gcongr; linarith
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hx_smul : (‖x‖ + 1 : ℝ) • (((‖x‖ + 1)⁻¹ : ℝ) • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  rw [← hx_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hx)

/-- Finite-dimensional norm-one projection witness on `Fin 2 → ℝ`: the closed unit ball admits a
norm-$1$ continuous linear projection preserving the closed unit ball whose range contains the
first standard basis vector. -/
theorem finTwo_closedBall_norm_one_proj :
    ∃ P : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      P.comp P = P ∧ ‖P‖ ≤ 1 ∧
      ({(fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)} : Set (Fin 2 → ℝ)) ⊆ Set.range P ∧
      P '' Metric.closedBall (0 : Fin 2 → ℝ) 1 ⊆ Metric.closedBall (0 : Fin 2 → ℝ) 1 := by
  have hw := finTwo_closedBall_isCompact_and_wcg
  have hA₀ : #({(fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)} : Set (Fin 2 → ℝ)) ≤
      Cardinal.aleph0 := by
    simp [Cardinal.one_le_aleph0]
  have hB₀ : #(∅ : Set (StrongDual ℝ (Fin 2 → ℝ))) ≤ Cardinal.aleph0 := by simp
  obtain ⟨P, hPP, hPnorm, hA, _, hPK, _⟩ :=
    exists_norm_one_proj_of_isCompact hw.1 hw.2.2 le_rfl hA₀ hB₀
  exact ⟨P, hPP, hPnorm, hA, hPK⟩

end WeakSpace
