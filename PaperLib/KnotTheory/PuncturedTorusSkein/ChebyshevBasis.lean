module

public import PaperLib.KnotTheory.PuncturedTorusSkein.ChebyshevLeading

import Mathlib.Tactic.Abel

/-!
# The Chebyshev--Peripheral Basis $\mathcal{M}_T$ and $\eta$-Divisibility

This module deduces from the unit-diagonal PBW triangularity in
`PaperLib.KnotTheory.PuncturedTorusSkein.ChebyshevLeading` that the Chebyshev--peripheral family
$\mathcal{M}_T = \{\eta^k\} \cup \{\eta^k \binom{p}{q}_T \mid (p, q) \in H \setminus \{(0,0)\}\}$
forms an unconditional free $R$-module basis `mtBasis` of `KnotTheory.PuncturedTorusSkein R A` over
any commutative ring $R$ and unit $A \in R^\times$, characterizes membership in `coordSpan A a b`
via $\mathcal{M}_T$-coordinates, proves $\eta$-regularity and
$\ker(\mathrm{fillPunctureAlgHom}) = \eta \cdot K_A(\Sigma_{1,1})$, and constructs the canonical
degree-decreasing $R$-linear exact division operator `divEta`.

## Main declarations

* `KnotTheory.PuncturedTorusSkein.mtBasis`,
  `KnotTheory.PuncturedTorusSkein.mtBasis_apply`,
  `KnotTheory.PuncturedTorusSkein.mem_coordSpan_mtBasis_iff`:
  unconditional $\mathcal{M}_T$ basis and $\mathcal{M}_T$-coordinate characterization of
  `coordSpan A a b`.
* `KnotTheory.PuncturedTorusSkein.divEta`,
  `KnotTheory.PuncturedTorusSkein.divEta_eta_mul`,
  `KnotTheory.PuncturedTorusSkein.eta_mul_cancel`,
  `KnotTheory.PuncturedTorusSkein.fillPunctureAlgHom_surjective`,
  `KnotTheory.PuncturedTorusSkein.eta_mul_divEta`,
  `KnotTheory.PuncturedTorusSkein.mem_ker_fillPunctureAlgHom_iff`,
  `KnotTheory.PuncturedTorusSkein.divEta_mem_coordSpan`:
  canonical exact division by $\eta$, $\eta$-regularity, surjectivity and kernel of
  puncture-filling, and degree-decreasing coordinate bounds.

## References

* Siki Wang, Helen Wong, *Fast Algorithm for Multiplication on the Skein Algebra of One-hole
  Torus*, arXiv:2405.20159 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace KnotTheory

namespace PuncturedTorusSkein

section ChebyshevBasis

variable {R : Type*} [CommRing R]

private def pbwDeg' (m : ℕ × ℕ × ℕ) : ℕ :=
  m.1 + m.2.1 + m.2.2

private lemma finsupp_finset_sum_apply {ι α β : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi _ => simp [Finset.sum_insert hi]

private lemma pbwBasis_repr_pbwMonomial (A : Rˣ) (m : ℕ × ℕ × ℕ) :
    (pbwBasis R A).repr (pbwMonomial A m) = Finsupp.single m (1 : R) := by
  rw [pbwBasis_repr_apply, pbwToFinsuppEquiv_pbwMonomial]

private lemma pbwDeg'_mtIndexEquiv_pos {idx : ℕ × HalfPlane} (hidx : idx ≠ (0, HalfPlane.zero)) :
    0 < pbwDeg' (mtIndexEquiv idx) := by
  by_contra h0
  have h1 : mtIndexEquiv idx = (0, 0, 0) := by
    rcases hm : mtIndexEquiv idx with ⟨a, b, c⟩
    rw [hm] at h0
    dsimp [pbwDeg'] at h0
    have : a = 0 ∧ b = 0 ∧ c = 0 := by omega
    rcases this with ⟨rfl, rfl, rfl⟩; rfl
  rw [← mtIndexEquiv_zero] at h1
  exact hidx (mtIndexEquiv.injective h1)

private lemma mtBasisElem_linearIndependent (A : Rˣ) :
    LinearIndependent R (mtBasisElem (R := R) A) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum idx hidx_s
  by_contra hc_ne
  let S := s.filter (fun i ↦ c i ≠ 0)
  have hS_ne : S.Nonempty := ⟨idx, Finset.mem_filter.mpr ⟨hidx_s, hc_ne⟩⟩
  obtain ⟨i₀, hi₀_S, hi₀_max⟩ := S.exists_max_image (fun i ↦ pbwDeg' (mtIndexEquiv i)) hS_ne
  have hi₀_ne : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_S).2
  set m₀ := mtIndexEquiv i₀
  have hlead : ∃ u₀ : Rˣ, ((pbwBasis R A).repr (mtBasisElem A i₀)) m₀ = u₀.val := by
    by_cases hi₀0 : i₀ = (0, HalfPlane.zero)
    · subst hi₀0
      refine ⟨1, ?_⟩
      rw [show m₀ = (0, 0, 0) from mtIndexEquiv_zero, mtBasisElem_zero_slope, pow_zero,
        ← pbwMonomial_zero A, pbwBasis_repr_pbwMonomial]
      simp
    · obtain ⟨u₀, hu₀⟩ := mtBasisElem_sub_leading_mem_pbwSpan (R := R) A i₀ hi₀0
      refine ⟨u₀, ?_⟩
      have hdeg_pos : 0 < pbwDeg' m₀ := pbwDeg'_mtIndexEquiv_pos hi₀0
      have hzero : ((pbwBasis R A).repr (mtBasisElem A i₀ - u₀.val • pbwMonomial A m₀)) m₀ = 0 := by
        by_contra hnz
        have hmem := (mem_pbwSpan_iff A (pbwDeg' m₀ - 1) _).mp hu₀ m₀
          (Finsupp.mem_support_iff.mpr hnz)
        dsimp [pbwDeg'] at hdeg_pos hmem; omega
      rw [map_sub, map_smul, sub_apply, smul_apply, pbwBasis_repr_pbwMonomial,
        Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_eq_zero] at hzero
      exact hzero
  obtain ⟨u₀, hu₀⟩ := hlead
  have hzero_other : ∀ i ∈ s, i ≠ i₀ → c i * ((pbwBasis R A).repr (mtBasisElem A i)) m₀ = 0 := by
    intro i hi hne
    by_cases hci : c i = 0
    · rw [hci, zero_mul]
    · have hi_S : i ∈ S := Finset.mem_filter.mpr ⟨hi, hci⟩
      have hle : pbwDeg' (mtIndexEquiv i) ≤ pbwDeg' m₀ := hi₀_max i hi_S
      have hm_ne : mtIndexEquiv i ≠ m₀ := fun h ↦ hne (mtIndexEquiv.injective h)
      have hcoord0 : ((pbwBasis R A).repr (mtBasisElem A i)) m₀ = 0 := by
        by_cases hi0 : i = (0, HalfPlane.zero)
        · subst hi0
          rw [mtBasisElem_zero_slope, pow_zero, ← pbwMonomial_zero A, pbwBasis_repr_pbwMonomial,
            Finsupp.single_eq_of_ne]
          rw [← mtIndexEquiv_zero]; exact hm_ne.symm
        · obtain ⟨ui, hui⟩ := mtBasisElem_sub_leading_mem_pbwSpan (R := R) A i hi0
          have hdeg_pos : 0 < pbwDeg' (mtIndexEquiv i) := pbwDeg'_mtIndexEquiv_pos hi0
          have hrem0 : ((pbwBasis R A).repr
              (mtBasisElem A i - ui.val • pbwMonomial A (mtIndexEquiv i))) m₀ = 0 := by
            by_contra hnz
            have hmem := (mem_pbwSpan_iff A (pbwDeg' (mtIndexEquiv i) - 1) _).mp hui m₀
              (Finsupp.mem_support_iff.mpr hnz)
            dsimp [pbwDeg'] at hle hdeg_pos hmem; omega
          rw [map_sub, map_smul, sub_apply, smul_apply, pbwBasis_repr_pbwMonomial,
            Finsupp.single_eq_of_ne hm_ne.symm, smul_zero, sub_zero] at hrem0
          exact hrem0
      rw [hcoord0, mul_zero]
  have heval := congr_arg (fun v ↦ ((pbwBasis R A).repr v) m₀) hsum
  rw [map_sum, finsupp_finset_sum_apply, map_zero, zero_apply] at heval
  simp only [map_smul, smul_apply, smul_eq_mul] at heval
  rw [Finset.sum_eq_single i₀
    (fun i hi hne ↦ hzero_other i hi hne)
    (fun hni ↦ absurd (Finset.mem_filter.mp hi₀_S).1 hni), hu₀] at heval
  have hci0 : c i₀ = 0 := by
    have := congr_arg (· * (↑u₀⁻¹ : R)) heval
    simpa [mul_assoc] using this
  exact hi₀_ne hci0

private lemma mtBasisElem_span (A : Rˣ) :
    ⊤ ≤ Submodule.span R (Set.range (mtBasisElem (R := R) A)) := by
  have hpbw : ∀ n : ℕ, pbwSpan (R := R) A n ≤ Submodule.span R (Set.range (mtBasisElem A)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [pbwSpan_def, Submodule.span_le]
      rintro _ ⟨a, b, c, habc, rfl⟩
      rw [← pbwMonomial_def A (a, b, c)]
      by_cases h0 : a + b + c = 0
      · have hab0 : a = 0 ∧ b = 0 ∧ c = 0 := by omega
        rcases hab0 with ⟨rfl, rfl, rfl⟩
        rw [pbwMonomial_zero]
        have h1 : (1 : PuncturedTorusSkein R A) = mtBasisElem A (0, HalfPlane.zero) := by simp
        rw [h1]
        exact Submodule.subset_span ⟨(0, HalfPlane.zero), rfl⟩
      · set m : ℕ × ℕ × ℕ := (a, b, c)
        set idx := mtIndexEquiv.symm m
        have hidx_ne : idx ≠ (0, HalfPlane.zero) := by
          intro h
          have hm := congr_arg mtIndexEquiv h
          rw [Equiv.apply_symm_apply, mtIndexEquiv_zero] at hm
          have ha : a = 0 := congr_arg Prod.fst hm
          have hb : b = 0 := congr_arg (fun t ↦ t.2.1) hm
          have hc : c = 0 := congr_arg (fun t ↦ t.2.2) hm
          omega
        obtain ⟨u, hu⟩ := mtBasisElem_sub_leading_mem_pbwSpan (R := R) A idx hidx_ne
        rw [Equiv.apply_symm_apply] at hu
        have hlt : pbwDeg' m - 1 < n := by dsimp [pbwDeg', m]; omega
        have hrem_mem := ih (pbwDeg' m - 1) hlt hu
        have helem_mem : mtBasisElem (R := R) A idx ∈
            Submodule.span R (Set.range (mtBasisElem A)) :=
          Submodule.subset_span ⟨idx, rfl⟩
        have hmon_eq : pbwMonomial (R := R) A m =
            (↑u⁻¹ : R) • (mtBasisElem A idx - (mtBasisElem A idx - u.val • pbwMonomial A m)) := by
          rw [sub_sub_cancel, smul_smul, Units.inv_mul, one_smul]
        rw [hmon_eq]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ helem_mem hrem_mem)
  intro v _
  rw [← (pbwBasis R A).linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  rw [pbwBasis_apply]
  exact Submodule.smul_mem _ _ (hpbw (pbwDeg' m) (pbwMonomial_mem_pbwSpan le_rfl))

/-- The unconditional $\mathcal{M}_T$-basis of `PuncturedTorusSkein R A` indexed by
$\mathbb{N} \times H$, where $(k, (0, 0)) \mapsto \eta^k$ and
$(k, (p, q)) \mapsto \eta^k \binom{p}{q}_T$ for $(p, q) \neq (0, 0)$. -/
noncomputable def mtBasis (A : Rˣ) :
    Module.Basis (ℕ × HalfPlane) R (PuncturedTorusSkein R A) :=
  Module.Basis.mk (mtBasisElem_linearIndependent A) (mtBasisElem_span A)

@[simp]
theorem mtBasis_apply (A : Rˣ) (idx : ℕ × HalfPlane) :
    mtBasis (R := R) A idx = mtBasisElem A idx := by
  rw [mtBasis, Module.Basis.coe_mk]

/-- Membership in `coordSpan A a b` characterized via $\mathcal{M}_T$-basis coordinates:
$u \in C_{a,b}$ if and only if every $(k, (p, q))$ in the $\mathcal{M}_T$-support of $u$ satisfies
$2k + |p| \le a$ and $2k + |q| \le b$. -/
theorem mem_coordSpan_mtBasis_iff (A : Rˣ) (a b : ℕ) (u : PuncturedTorusSkein R A) :
    u ∈ coordSpan A a b ↔
      ∀ idx ∈ ((mtBasis (R := R) A).repr u).support,
        2 * idx.1 + idx.2.p.natAbs ≤ a ∧ 2 * idx.1 + idx.2.q.natAbs ≤ b := by
  constructor
  · intro hu
    set f := (mtBasis (R := R) A).repr u
    have hu_sum : u = f.support.sum (fun idx ↦ f idx • mtBasisElem A idx) := by
      have h := (mtBasis (R := R) A).linearCombination_repr u
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
      simpa [f] using h.symm
    have hcoord_bound : ∀ (w : ℕ × HalfPlane → ℕ) (proj : ℕ × ℕ × ℕ → ℕ) (bound : ℕ),
        (∀ idx, proj (mtIndexEquiv idx) = w idx) →
        (∀ idx, ∀ m ∈ ((pbwBasis R A).repr (mtBasisElem A idx)).support, proj m ≤ w idx) →
        (∀ m, proj m ≤ pbwDeg' m) →
        (∀ m ∈ ((pbwBasis R A).repr u).support, proj m ≤ bound) →
        w (0, HalfPlane.zero) = 0 →
        ∀ idx ∈ f.support, w idx ≤ bound := by
      intro w proj bound hproj_eq hproj_supp hproj_le_deg hu_proj hw0
      by_contra hnot
      push Not at hnot
      obtain ⟨idx₁, hidx₁, hgt₁⟩ := hnot
      obtain ⟨i_max, hi_max_s, hi_max⟩ :=
        f.support.exists_max_image w ⟨idx₁, hidx₁⟩
      set M := w i_max
      have hM_gt : bound < M := lt_of_lt_of_le hgt₁ (hi_max idx₁ hidx₁)
      let T := f.support.filter (fun i ↦ w i = M)
      have hT_ne : T.Nonempty := ⟨i_max, Finset.mem_filter.mpr ⟨hi_max_s, rfl⟩⟩
      obtain ⟨i₀, hi₀_T, hi₀_deg⟩ := T.exists_max_image (fun i ↦ pbwDeg' (mtIndexEquiv i)) hT_ne
      have hi₀_s : i₀ ∈ f.support := (Finset.mem_filter.mp hi₀_T).1
      have hi₀_M : w i₀ = M := (Finset.mem_filter.mp hi₀_T).2
      have hi₀_ne0 : i₀ ≠ (0, HalfPlane.zero) := by
        intro h; rw [h, hw0] at hi₀_M; omega
      set m₀ := mtIndexEquiv i₀
      obtain ⟨u₀, hu₀⟩ := mtBasisElem_sub_leading_mem_pbwSpan (R := R) A i₀ hi₀_ne0
      have hdeg_pos : 0 < pbwDeg' m₀ := pbwDeg'_mtIndexEquiv_pos hi₀_ne0
      have hlead : ((pbwBasis R A).repr (mtBasisElem A i₀)) m₀ = u₀.val := by
        have hz : ((pbwBasis R A).repr (mtBasisElem A i₀ - u₀.val • pbwMonomial A m₀)) m₀ = 0 := by
          by_contra hnz
          have hmem := (mem_pbwSpan_iff A (pbwDeg' m₀ - 1) _).mp hu₀ m₀
            (Finsupp.mem_support_iff.mpr hnz)
          dsimp [pbwDeg'] at hdeg_pos hmem; omega
        rw [map_sub, map_smul, sub_apply, smul_apply, pbwBasis_repr_pbwMonomial,
          Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_eq_zero] at hz
        exact hz
      have hother : ∀ i ∈ f.support, i ≠ i₀ →
          ((pbwBasis R A).repr (mtBasisElem A i)) m₀ = 0 := by
        intro i hi hne
        have hle_M : w i ≤ M := hi_max i hi
        by_cases hlt_M : w i < M
        · by_contra hnz
          have hmem := hproj_supp i m₀ (Finsupp.mem_support_iff.mpr hnz)
          have h1 := hproj_eq i₀
          change proj m₀ = w i₀ at h1
          omega
        · have heq_M : w i = M := by omega
          have hi_T : i ∈ T := Finset.mem_filter.mpr ⟨hi, heq_M⟩
          have hdeg_le : pbwDeg' (mtIndexEquiv i) ≤ pbwDeg' m₀ := hi₀_deg i hi_T
          have hi_ne0 : i ≠ (0, HalfPlane.zero) := by
            intro h; rw [h, hw0] at heq_M; omega
          obtain ⟨ui, hui⟩ := mtBasisElem_sub_leading_mem_pbwSpan (R := R) A i hi_ne0
          have hm_ne : mtIndexEquiv i ≠ m₀ := fun h ↦ hne (mtIndexEquiv.injective h)
          have hdeg_i : 0 < pbwDeg' (mtIndexEquiv i) := pbwDeg'_mtIndexEquiv_pos hi_ne0
          have hz : ((pbwBasis R A).repr
              (mtBasisElem A i - ui.val • pbwMonomial A (mtIndexEquiv i))) m₀ = 0 := by
            by_contra hnz
            have hmem := (mem_pbwSpan_iff A (pbwDeg' (mtIndexEquiv i) - 1) _).mp hui m₀
              (Finsupp.mem_support_iff.mpr hnz)
            dsimp [pbwDeg'] at hdeg_le hdeg_i hmem; omega
          rw [map_sub, map_smul, sub_apply, smul_apply, pbwBasis_repr_pbwMonomial,
            Finsupp.single_eq_of_ne hm_ne.symm, smul_zero, sub_zero] at hz
          exact hz
      have hcoord : ((pbwBasis R A).repr u) m₀ = f i₀ * u₀.val := by
        conv_lhs => rw [hu_sum]
        rw [map_sum, finsupp_finset_sum_apply]
        simp only [map_smul, smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i₀
          (fun i hi hne ↦ by rw [hother i hi hne, mul_zero])
          (fun hni ↦ absurd hi₀_s hni), hlead]
      have hcoord_ne : ((pbwBasis R A).repr u) m₀ ≠ 0 := by
        rw [hcoord]
        intro h0
        have hfi0 : f i₀ = 0 := by
          have := congr_arg (· * (↑u₀⁻¹ : R)) h0
          simpa [mul_assoc] using this
        exact Finsupp.mem_support_iff.mp hi₀_s hfi0
      have hbd := hu_proj m₀ (Finsupp.mem_support_iff.mpr hcoord_ne)
      have h1 := hproj_eq i₀
      change proj m₀ = w i₀ at h1
      omega
    have hfst := hcoord_bound
      (fun idx ↦ 2 * idx.1 + idx.2.p.natAbs) (fun m ↦ m.1 + m.2.2) a
      (fun idx ↦ mtIndexEquiv_deg_fst idx.1 idx.2)
      (fun idx m hm ↦
        ((mem_coordSpan_iff A _ _ _).mp (mtBasisElem_mem_coordSpan A idx.1 idx.2) m hm).1)
      (fun m ↦ by dsimp [pbwDeg']; omega)
      (fun m hm ↦ ((mem_coordSpan_iff A a b u).mp hu m hm).1)
      (by simp)
    have hsnd := hcoord_bound
      (fun idx ↦ 2 * idx.1 + idx.2.q.natAbs) (fun m ↦ m.2.1 + m.2.2) b
      (fun idx ↦ mtIndexEquiv_deg_snd idx.1 idx.2)
      (fun idx m hm ↦
        ((mem_coordSpan_iff A _ _ _).mp (mtBasisElem_mem_coordSpan A idx.1 idx.2) m hm).2)
      (fun m ↦ by dsimp [pbwDeg']; omega)
      (fun m hm ↦ ((mem_coordSpan_iff A a b u).mp hu m hm).2)
      (by simp)
    exact fun idx hidx ↦ ⟨hfst idx hidx, hsnd idx hidx⟩
  · intro h
    rw [← (mtBasis (R := R) A).linearCombination_repr u, Finsupp.linearCombination_apply,
      Finsupp.sum]
    refine Submodule.sum_mem _ fun idx hidx ↦ ?_
    rw [mtBasis_apply]
    exact Submodule.smul_mem _ _
      (coordSpan_mono A (h idx hidx).1 (h idx hidx).2 (mtBasisElem_mem_coordSpan A idx.1 idx.2))

/-- Canonical $R$-linear exact division operator $\mathrm{div}_\eta$ on $K_A(\Sigma_{1,1})$,
sending $\eta^{k+1} \binom{p}{q}_{T'} \mapsto \eta^k \binom{p}{q}_{T'}$ and $\binom{p}{q}_{T'}
\mapsto 0$. -/
noncomputable def divEta (A : Rˣ) : PuncturedTorusSkein R A →ₗ[R] PuncturedTorusSkein R A :=
  (mtBasis (R := R) A).constr R fun idx ↦
    match idx.1 with
    | 0 => 0
    | k + 1 => mtBasisElem A (k, idx.2)

@[simp]
theorem divEta_mtBasisElem_zero (A : Rˣ) (s : HalfPlane) :
    divEta (R := R) A (mtBasisElem A (0, s)) = 0 := by
  rw [divEta, ← mtBasis_apply, Module.Basis.constr_basis]

@[simp]
theorem divEta_mtBasisElem_succ (A : Rˣ) (k : ℕ) (s : HalfPlane) :
    divEta (R := R) A (mtBasisElem A (k + 1, s)) = mtBasisElem A (k, s) := by
  rw [divEta, ← mtBasis_apply, Module.Basis.constr_basis]

/-- Left inverse property $\mathrm{div}_\eta(\eta u) = u$ for every $u \in K_A(\Sigma_{1,1})$. -/
@[simp]
theorem divEta_eta_mul (A : Rˣ) (u : PuncturedTorusSkein R A) :
    divEta (R := R) A (eta A * u) = u := by
  have h : (divEta (R := R) A ∘ₗ LinearMap.mulLeft R (eta A)) = LinearMap.id := by
    apply (mtBasis (R := R) A).ext
    rintro ⟨k, s⟩
    simp [mtBasis_apply]
  exact DFunLike.congr_fun h u

/-- Multiplication by $\eta$ is injective on $K_A(\Sigma_{1,1})$ over any commutative ring $R$. -/
theorem eta_mul_cancel (A : Rˣ) {u v : PuncturedTorusSkein R A}
    (h : eta (R := R) A * u = eta A * v) : u = v := by
  have h' := congr_arg (divEta A) h
  simpa using h'

/-- The puncture-filling homomorphism $\iota \colon K_A(\Sigma_{1,1}) \to K_A(T^2)$ is
surjective. -/
theorem fillPunctureAlgHom_surjective (A : Rˣ) :
    Function.Surjective (fillPunctureAlgHom (R := R) A) := by
  intro w
  have hmem : w ∈ LinearMap.range (fillPunctureAlgHom (R := R) A).toLinearMap := by
    have htop : LinearMap.range (fillPunctureAlgHom (R := R) A).toLinearMap = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have he : TorusSkein.emptyLink R A ∈
          LinearMap.range (fillPunctureAlgHom (R := R) A).toLinearMap :=
        ⟨1, by rw [AlgHom.toLinearMap_apply, map_one]; rfl⟩
      have hc : ∀ m l : ℤ, TorusSkein.curve R A m l ∈
          LinearMap.range (fillPunctureAlgHom (R := R) A).toLinearMap :=
        fun m l ↦ ⟨torusCurve A m l, fillPunctureAlgHom_torusCurve A m l⟩
      have hproj : ((LinearMap.range (fillPunctureAlgHom (R := R) A).toLinearMap).mkQ) = 0 := by
        apply TorusSkein.linearMap_ext
        · exact (Submodule.Quotient.mk_eq_zero _).mpr he
        · intro m l; exact (Submodule.Quotient.mk_eq_zero _).mpr (hc m l)
      exact (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun hproj v)
    rw [htop]; trivial
  exact hmem

private noncomputable def torusSkeinToHalfPlane (A : Rˣ) :
    TorusSkein R A →ₗ[R] (HalfPlane →₀ R) :=
  TorusSkein.liftLinear (Finsupp.single HalfPlane.zero (1 : R))
    (fun m l ↦ if m = 0 ∧ l = 0 then (2 : R) • Finsupp.single HalfPlane.zero (1 : R)
      else Finsupp.single (HalfPlane.toHalfPlane m l) (1 : R))
    (fun m l ↦ by
      by_cases h0 : m = 0 ∧ l = 0
      · rcases h0 with ⟨rfl, rfl⟩; simp
      · have hneg : ¬(-m = 0 ∧ -l = 0) := by omega
        rw [ite_eq_right hneg, ite_eq_right h0, HalfPlane.toHalfPlane_neg])
    (by simp)

private lemma torusSkeinToHalfPlane_fillPuncture_mtBasisElem (A : Rˣ) (k : ℕ) (s : HalfPlane) :
    torusSkeinToHalfPlane (R := R) A (fillPunctureAlgHom A (mtBasisElem A (k, s))) =
      if k = 0 then Finsupp.single s (1 : R) else 0 := by
  rcases k with _ | k
  · simp only [↓reduceIte]
    by_cases hs : s = HalfPlane.zero
    · subst hs
      rw [mtBasisElem_zero_slope, pow_zero, map_one]
      have h1 : (1 : TorusSkein R A) = TorusSkein.emptyLink R A := rfl
      rw [h1, torusSkeinToHalfPlane, TorusSkein.liftLinear_emptyLink]
    · have hne : ¬(s.p = 0 ∧ s.q = 0) := fun h ↦ hs (by ext <;> simp [h.1, h.2])
      rw [mtBasisElem_of_ne_zero A 0 hs, pow_zero, one_mul, fillPunctureAlgHom_torusCurve,
        torusSkeinToHalfPlane, TorusSkein.liftLinear_curve, ite_eq_right hne,
        HalfPlane.toHalfPlane_self]
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [mtBasisElem_def, map_mul, map_pow, fillPunctureAlgHom_eta, zero_pow (Nat.succ_ne_zero k),
      zero_mul, map_zero]

/-- Exact division identity $\eta \cdot \mathrm{div}_\eta(u) = u$ whenever $\iota(u) = 0$. -/
theorem eta_mul_divEta (A : Rˣ) {u : PuncturedTorusSkein R A}
    (hu : fillPunctureAlgHom (R := R) A u = 0) :
    eta A * divEta A u = u := by
  set f := (mtBasis (R := R) A).repr u
  have hf0 : ∀ s : HalfPlane, f (0, s) = 0 := by
    intro s
    have hcomp := congr_arg (torusSkeinToHalfPlane (R := R) A) hu
    rw [map_zero, ← (mtBasis (R := R) A).linearCombination_repr u, Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum, map_sum] at hcomp
    have heval := congr_arg (fun g : HalfPlane →₀ R ↦ g s) hcomp
    rw [finsupp_finset_sum_apply, zero_apply] at heval
    simp only [map_smul, mtBasis_apply, smul_apply, smul_eq_mul] at heval
    have hsum_eq :
        ∑ x ∈ f.support,
          f x * (torusSkeinToHalfPlane (R := R) A (fillPunctureAlgHom A (mtBasisElem A x))) s =
        f (0, s) := by
      have hterm : ∀ x : ℕ × HalfPlane,
          f x * (torusSkeinToHalfPlane (R := R) A (fillPunctureAlgHom A (mtBasisElem A x))) s =
          if x = (0, s) then f (0, s) else 0 := by
        rintro ⟨k, s'⟩
        rw [torusSkeinToHalfPlane_fillPuncture_mtBasisElem]
        rcases k with _ | k
        · by_cases hs' : s' = s
          · subst hs'; simp
          · have hne : (0, s') ≠ (0, s) := fun h ↦ hs' (congr_arg Prod.snd h)
            simp [hne, Finsupp.single_eq_of_ne' hs']
        · simp
      rw [Finset.sum_congr rfl (fun x _ ↦ hterm x)]
      simp [f]
    rw [hsum_eq] at heval
    exact heval
  conv_rhs => rw [← (mtBasis (R := R) A).linearCombination_repr u]
  conv_lhs => rw [← (mtBasis (R := R) A).linearCombination_repr u]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rcases idx with ⟨k, s⟩
  rcases k with _ | k
  · simp [f, hf0 s]
  · rw [map_smul, mtBasis_apply, divEta_mtBasisElem_succ, mul_smul_comm, eta_mul_mtBasisElem]

/-- The kernel of `fillPunctureAlgHom A` is precisely the principal ideal $\eta \cdot
K_A(\Sigma_{1,1})$. -/
theorem mem_ker_fillPunctureAlgHom_iff (A : Rˣ) (u : PuncturedTorusSkein R A) :
    fillPunctureAlgHom (R := R) A u = 0 ↔ ∃ v : PuncturedTorusSkein R A, u = eta A * v := by
  constructor
  · intro hu
    exact ⟨divEta A u, (eta_mul_divEta A hu).symm⟩
  · rintro ⟨v, rfl⟩
    rw [map_mul, fillPunctureAlgHom_eta, zero_mul]

/-- Exact division by $\eta$ lowers both coordinate degrees by $2$:
$\mathrm{div}_\eta(C_{a, b}) \subseteq C_{a - 2, b - 2}$. -/
theorem divEta_mem_coordSpan (A : Rˣ) {a b : ℕ} {u : PuncturedTorusSkein R A}
    (hu : u ∈ coordSpan A a b) :
    divEta A u ∈ coordSpan A (a - 2) (b - 2) := by
  have hsupp := (mem_coordSpan_mtBasis_iff A a b u).mp hu
  rw [← (mtBasis (R := R) A).linearCombination_repr u, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum]
  refine Submodule.sum_mem _ fun idx hidx ↦ ?_
  rw [map_smul, mtBasis_apply]
  rcases idx with ⟨k, s⟩
  rcases k with _ | k
  · rw [divEta_mtBasisElem_zero, smul_zero]; exact Submodule.zero_mem _
  · rw [divEta_mtBasisElem_succ]
    have hbd := hsupp (k + 1, s) hidx
    dsimp only at hbd
    refine Submodule.smul_mem _ _ ?_
    exact coordSpan_mono A (by omega) (by omega) (mtBasisElem_mem_coordSpan A k s)

end ChebyshevBasis

end PuncturedTorusSkein

end KnotTheory
