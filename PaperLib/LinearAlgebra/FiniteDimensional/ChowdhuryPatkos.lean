module

public import PaperLib.LinearAlgebra.FiniteDimensional.RealGaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Algebra.Field.ZMod

/-!
# The Chowdhury–Patkós Subspace Co-Shadow Theorem and Subspace Lovász Shadow Bound

This module develops the extremal shadow and co-shadow theory of uniform subspace families in a
finite-dimensional left vector space $V$ over a finite division ring $F$ of cardinality
$q = \mathrm{Nat.card}\, F$:
- **Canonical subspace co-shadow and lower shadow**: `Submodule.subspaceCoShadow`
  ($\chi_k(\mathcal{H})$, the $(k + 1)$-dimensional subspaces of $V$ whose $k$-dimensional
  subspaces all lie in $\mathcal{H}$) and `Submodule.subspaceShadow` ($\partial_k(\mathcal{H})$,
  the $(k - 1)$-dimensional subspaces of $V$ contained in at least one member of $\mathcal{H}$),
  with membership equivalences, monotonicity, exact Grassmannian evaluations inside an ambient
  subspace $M \le V$, and the unit-inclusion adjunction
  $\mathcal{H} \subseteq \chi_{k - 1}(\partial_k(\mathcal{H}))$ for $k$-uniform families
  ($k \ge 1$).
- **Chowdhury–Patkós co-shadow theorem and equality rigidity**: for $k \ge 1$, any $k$-uniform
  family $\mathcal{H}$ of subspaces of $V$, and any real parameter $m \ge k$ satisfying
  $|\mathcal{H}| = \binom{m}{k}_q$, the co-shadow obeys $|\chi_k(\mathcal{H})| \le
  \binom{m}{k + 1}_q$ (`Submodule.card_subspaceCoShadow_le_realQBinom`), with equality if and only
  if $m = m_0 \in \mathbb{N}$ ($m_0 \ge k$) and $\mathcal{H}$ consists of all $k$-dimensional
  subspaces of an $m_0$-dimensional subspace $M \le V$
  (`Submodule.card_subspaceCoShadow_eq_realQBinom_iff`).
- **Subspace Lovász lower-shadow theorem and equality rigidity**: deducing via the shadow/co-shadow
  adjunction that whenever $k \ge 1$, $m \ge k$, and $|\mathcal{H}| \ge \binom{m}{k}_q$, the lower
  shadow satisfies $|\partial_k(\mathcal{H})| \ge \binom{m}{k - 1}_q$
  (`Submodule.realQBinom_le_card_subspaceShadow`), and for $k \ge 2$ and $|\mathcal{H}| =
  \binom{m}{k}_q$, equality $|\partial_k(\mathcal{H})| = \binom{m}{k - 1}_q$ holds if and only if
  $\mathcal{H}$ is the full $k$-Grassmannian of an $m_0$-dimensional subspace $M \le V$ with
  $m_0 = m$ (`Submodule.card_subspaceShadow_eq_realQBinom_iff`).
- **Concrete `[Nontrivial]` witnesses over $\mathbb{F}_2$**: attainment, strict non-attainment, and
  hypothesis-sharpness witnesses on $\mathbb{F}_2^4$.

## Main declarations

- `Submodule.subspaceCoShadow`, `Submodule.subspaceCoShadow_def`,
  `Submodule.mem_subspaceCoShadow_iff`, `Submodule.subspaceCoShadow_mono`,
  `Submodule.mem_subspaceCoShadow_iff_of_forall_mem_iff`,
  `Submodule.card_subspaceCoShadow_of_eq_le`: subspace co-shadow $\chi_k(\mathcal{H})$,
  monotonicity, and evaluation on full subspace Grassmannians $\mathcal{G}_k(M)$.
- `Submodule.subspaceShadow`, `Submodule.subspaceShadow_def`, `Submodule.subspaceShadow_zero`,
  `Submodule.mem_subspaceShadow_iff`, `Submodule.subspaceShadow_mono`,
  `Submodule.card_subspaceShadow_of_eq_le`,
  `Submodule.subset_subspaceCoShadow_subspaceShadow`: subspace lower shadow
  $\partial_k(\mathcal{H})$, zero-rank boundary, monotonicity, Grassmannian evaluation, and
  co-shadow adjunction.
- `Submodule.card_subspaceCoShadow_le_realQBinom`,
  `Submodule.card_subspaceCoShadow_eq_realQBinom_iff`: the Chowdhury–Patkós upper bound and exact
  Grassmannian equality characterization.
- `Submodule.realQBinom_le_card_subspaceShadow`,
  `Submodule.realQBinom_le_card_subspaceShadow_of_card_eq`,
  `Submodule.card_subspaceShadow_eq_realQBinom_iff`: the subspace Lovász lower-shadow bound and
  equality characterization for $k \ge 2$.
- `Submodule.exists_subspaceShadow_attainment_zmod_two_fin_four`,
  `Submodule.exists_subspaceCoShadow_strict_lt_zmod_two_fin_four`,
  `Submodule.subspaceShadow_empty_lt_realQBinom_zmod_two_fin_four`,
  `Submodule.exists_card_subspaceShadow_eq_one_non_nat_zmod_two_fin_four`: concrete attainment and
  sharpness witnesses on `Fin 4 → ZMod 2`.

## References

* Yunjing Shan, Junling Zhou, *On cover-free families of finite vector spaces*, arXiv:2407.20614
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Real
open scoped Finset

namespace Submodule

section SubspaceLatticeHelpers

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

private lemma span_singleton_smul_eq_of_ne {v : V} {c : F} (hc : c ≠ 0) :
    (F ∙ (c • v)) = (F ∙ v) := by
  refine le_antisymm
    (span_le.mpr (Set.singleton_subset_iff.mpr (smul_mem _ c (mem_span_singleton_self v)))) ?_
  rw [span_le, Set.singleton_subset_iff]
  have hmem : c⁻¹ • (c • v) ∈ (F ∙ (c • v)) := smul_mem _ c⁻¹ (mem_span_singleton_self _)
  simpa [smul_smul, inv_mul_cancel₀ hc] using hmem

variable [FiniteDimensional F V]

private lemma exists_le_and_le_and_finrank_eq_of_le {u a : Submodule F V} (hua : u ≤ a) {h : ℕ}
    (huh : Module.finrank F u ≤ h) (hha : h ≤ Module.finrank F a) :
    ∃ w : Submodule F V, u ≤ w ∧ w ≤ a ∧ Module.finrank F w = h := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huh
  clear huh
  induction d with
  | zero => exact ⟨u, le_rfl, hua, Nat.add_zero _⟩
  | succ d ih =>
    obtain ⟨w, huw, hwa, hdimw⟩ := ih (Nat.le_of_succ_le hha)
    have hnotle : ¬ a ≤ w := fun haw ↦ by
      have := finrank_mono haw
      omega
    obtain ⟨v, hva, hvw⟩ := not_le_iff_exists_mem_notMem.mp hnotle
    refine ⟨w ⊔ F ∙ v, huw.trans le_sup_left,
      sup_le hwa (span_le.mpr (Set.singleton_subset_iff.mpr hva)), ?_⟩
    rw [finrank_sup_span_singleton hvw, hdimw, add_assoc]

private lemma sup_eq_of_le_of_finrank_one_of_not_le {H L T : Submodule F V}
    (hHT : H ≤ T) (hLT : L ≤ T) (hLdim : Module.finrank F L = 1)
    (hTdim : Module.finrank F T = Module.finrank F H + 1) (hnot : ¬ L ≤ H) :
    H ⊔ L = T := by
  have hinf_zero : Module.finrank F ↥(H ⊓ L) = 0 := by
    have hle : Module.finrank F ↥(H ⊓ L) ≤ 1 := hLdim ▸ finrank_mono inf_le_right
    rcases Nat.eq_zero_or_pos (Module.finrank F ↥(H ⊓ L)) with h0 | hpos
    · exact h0
    · exfalso
      have h1 : Module.finrank F ↥(H ⊓ L) = 1 := by omega
      have heq : H ⊓ L = L := eq_of_le_of_finrank_eq inf_le_right (h1.trans hLdim.symm)
      exact hnot (heq ▸ inf_le_left)
  refine eq_of_le_of_finrank_eq (sup_le hHT hLT) ?_
  have hsup := finrank_sup_add_finrank_inf_eq H L
  omega

private lemma finrank_map_mkQ_add_of_le {L A : Submodule F V} (hLA : L ≤ A) :
    Module.finrank F ↥(A.map L.mkQ) + Module.finrank F L = Module.finrank F A := by
  let f : A →ₗ[F] (V ⧸ L) := L.mkQ.domRestrict A
  have hker : LinearMap.ker f = L.comap A.subtype := by
    ext x
    simp [f, LinearMap.mem_ker]
  have h := (LinearMap.ker f).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq f.quotKerEquivRange, LinearMap.range_domRestrict, hker,
    (comapSubtypeEquivOfLe hLA).finrank_eq] at h
  exact h

private lemma finrank_comap_mkQ (L : Submodule F V) (P : Submodule F (V ⧸ L)) :
    Module.finrank F ↥(P.comap L.mkQ) = Module.finrank F P + Module.finrank F L := by
  have hle : L ≤ P.comap L.mkQ := le_comap_mkQ L P
  have hmap : (P.comap L.mkQ).map L.mkQ = P := map_comap_eq_self (by simp)
  have h := finrank_map_mkQ_add_of_le hle
  rw [hmap] at h
  exact h.symm

end SubspaceLatticeHelpers

section SubspaceShadows

/-- In a finite-dimensional left vector space $V$ over a finite division ring $F$, the
*subspace co-shadow* $\chi_k(\mathcal{H})$ of a finite family $\mathcal{H}$ of subspaces of $V$ is
the finite set of $(k + 1)$-dimensional subspaces $T \le V$ all of whose $k$-dimensional subspaces
belong to $\mathcal{H}$. -/
noncomputable def subspaceCoShadow (F V : Type*) [DivisionRing F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (k : ℕ) (ℋ : Finset (Submodule F V)) :
    Finset (Submodule F V) :=
  have : Finite V := Module.finite_of_finite F
  (Set.toFinite
    {T : Submodule F V |
      Module.finrank F T = k + 1 ∧
        ∀ ⦃H : Submodule F V⦄, H ≤ T → Module.finrank F H = k → H ∈ ℋ}).toFinset

/-- Definitional unfolding of `Submodule.subspaceCoShadow`. -/
theorem subspaceCoShadow_def (F V : Type*) [DivisionRing F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (k : ℕ) (ℋ : Finset (Submodule F V)) :
    subspaceCoShadow F V k ℋ =
      have : Finite V := Module.finite_of_finite F
      (Set.toFinite
        {T : Submodule F V |
          Module.finrank F T = k + 1 ∧
            ∀ ⦃H : Submodule F V⦄, H ≤ T → Module.finrank F H = k → H ∈ ℋ}).toFinset :=
  rfl

/-- In a finite-dimensional left vector space $V$ over a finite division ring $F$, the
*subspace lower shadow* $\partial_k(\mathcal{H})$ of a finite family $\mathcal{H}$ of subspaces of
$V$ is empty at $k = 0$, and for $k \ge 1$ is the finite set of $(k - 1)$-dimensional subspaces
$G \le V$ contained in at least one member $H \in \mathcal{H}$. -/
noncomputable def subspaceShadow (F V : Type*) [DivisionRing F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (k : ℕ) (ℋ : Finset (Submodule F V)) :
    Finset (Submodule F V) :=
  if 1 ≤ k then
    have : Finite V := Module.finite_of_finite F
    (Set.toFinite
      {G : Submodule F V | Module.finrank F G = k - 1 ∧ ∃ H ∈ ℋ, G ≤ H}).toFinset
  else ∅

/-- Definitional unfolding of `Submodule.subspaceShadow`. -/
theorem subspaceShadow_def (F V : Type*) [DivisionRing F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (k : ℕ) (ℋ : Finset (Submodule F V)) :
    subspaceShadow F V k ℋ =
      if 1 ≤ k then
        have : Finite V := Module.finite_of_finite F
        (Set.toFinite
          {G : Submodule F V | Module.finrank F G = k - 1 ∧ ∃ H ∈ ℋ, G ≤ H}).toFinset
      else ∅ :=
  rfl

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- At rank $k = 0$, the subspace lower shadow $\partial_0(\mathcal{H})$ is empty. -/
@[simp, grind =]
theorem subspaceShadow_zero (ℋ : Finset (Submodule F V)) :
    subspaceShadow F V 0 ℋ = ∅ := rfl

/-- A subspace $T \le V$ belongs to `Submodule.subspaceCoShadow F V k ℋ` if and only if
$\dim_F T = k + 1$ and every $k$-dimensional subspace $H \le T$ belongs to $\mathcal{H}$. -/
@[simp, grind =]
theorem mem_subspaceCoShadow_iff {k : ℕ} {ℋ : Finset (Submodule F V)} {T : Submodule F V} :
    T ∈ subspaceCoShadow F V k ℋ ↔
      Module.finrank F T = k + 1 ∧
        ∀ ⦃H : Submodule F V⦄, H ≤ T → Module.finrank F H = k → H ∈ ℋ := by
  simp [subspaceCoShadow_def]

/-- A subspace $G \le V$ belongs to `Submodule.subspaceShadow F V k ℋ` if and only if $k \ge 1$,
$\dim_F G = k - 1$, and $G \le H$ for at least one $H \in \mathcal{H}$. -/
@[simp, grind =]
theorem mem_subspaceShadow_iff {k : ℕ} {ℋ : Finset (Submodule F V)} {G : Submodule F V} :
    G ∈ subspaceShadow F V k ℋ ↔ 1 ≤ k ∧ Module.finrank F G = k - 1 ∧ ∃ H ∈ ℋ, G ≤ H := by
  rw [subspaceShadow_def]
  split_ifs with hk <;> simp [hk]

/-- Monotonicity of `Submodule.subspaceCoShadow` with respect to family inclusion. -/
theorem subspaceCoShadow_mono {k : ℕ} {ℋ₁ ℋ₂ : Finset (Submodule F V)} (h : ℋ₁ ⊆ ℋ₂) :
    subspaceCoShadow F V k ℋ₁ ⊆ subspaceCoShadow F V k ℋ₂ := by
  intro T hT
  rw [mem_subspaceCoShadow_iff] at hT ⊢
  exact ⟨hT.1, fun H hHT hHdim ↦ h (hT.2 hHT hHdim)⟩

/-- Monotonicity of `Submodule.subspaceShadow` with respect to family inclusion. -/
theorem subspaceShadow_mono {k : ℕ} {ℋ₁ ℋ₂ : Finset (Submodule F V)} (h : ℋ₁ ⊆ ℋ₂) :
    subspaceShadow F V k ℋ₁ ⊆ subspaceShadow F V k ℋ₂ := by
  intro G hG
  rw [mem_subspaceShadow_iff] at hG ⊢
  obtain ⟨hk, hdim, H, hH, hGH⟩ := hG
  exact ⟨hk, hdim, H, h hH, hGH⟩

/-- For $k \ge 1$, if $\mathcal{H}$ consists of all $k$-dimensional subspaces contained in an
ambient subspace $M \le V$, then $\chi_k(\mathcal{H})$ consists precisely of all
$(k + 1)$-dimensional subspaces contained in $M$. -/
theorem mem_subspaceCoShadow_iff_of_forall_mem_iff {k : ℕ} (hk : 1 ≤ k)
    {ℋ : Finset (Submodule F V)} {M : Submodule F V}
    (hℋ : ∀ H : Submodule F V, H ∈ ℋ ↔ H ≤ M ∧ Module.finrank F H = k) {T : Submodule F V} :
    T ∈ subspaceCoShadow F V k ℋ ↔ T ≤ M ∧ Module.finrank F T = k + 1 := by
  rw [mem_subspaceCoShadow_iff]
  refine ⟨fun ⟨hTdim, hTsub⟩ ↦ ⟨fun v hvT ↦ ?_, hTdim⟩,
    fun ⟨hTM, hTdim⟩ ↦ ⟨hTdim, fun H hHT hHdim ↦ (hℋ H).mpr ⟨hHT.trans hTM, hHdim⟩⟩⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · exact M.zero_mem
  · have hv_le : (F ∙ v) ≤ T := span_le.mpr (Set.singleton_subset_iff.mpr hvT)
    have hv_dim : Module.finrank F (F ∙ v) = 1 := finrank_span_singleton hv0
    obtain ⟨H, hvH, hHT, hHdim⟩ :=
      exists_le_and_le_and_finrank_eq_of_le hv_le (h := k) (by omega) (by omega)
    exact ((hℋ H).mp (hTsub hHT hHdim)).1 (hvH (mem_span_singleton_self v))

/-- Evaluating the subspace co-shadow on the full $k$-Grassmannian of an $m_0$-dimensional subspace
$M \le V$ ($k \ge 1$) yields cardinality $\binom{m_0}{k + 1}_{|F|}$. -/
theorem card_subspaceCoShadow_of_eq_le {k m₀ : ℕ} (hk : 1 ≤ k)
    {ℋ : Finset (Submodule F V)} {M : Submodule F V} (hM : Module.finrank F M = m₀)
    (hℋ : ∀ H : Submodule F V, H ∈ ℋ ↔ H ≤ M ∧ Module.finrank F H = k) :
    #(subspaceCoShadow F V k ℋ) = qBinom (Nat.card F) m₀ (k + 1) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  classical
  have heq :
      subspaceCoShadow F V k ℋ =
        Finset.univ.filter (fun T : Submodule F V ↦ T ≤ M ∧ Module.finrank F T = k + 1) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_subspaceCoShadow_iff_of_forall_mem_iff hk hℋ
  rw [heq, card_le_and_finrank_eq M (k + 1), hM, Nat.card_eq_fintype_card]

/-- Evaluating the subspace lower shadow on the full $k$-Grassmannian of an $m_0$-dimensional
subspace $M \le V$ ($1 \le k \le m_0$) yields cardinality $\binom{m_0}{k - 1}_{|F|}$. -/
theorem card_subspaceShadow_of_eq_le {k m₀ : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m₀)
    {ℋ : Finset (Submodule F V)} {M : Submodule F V} (hM : Module.finrank F M = m₀)
    (hℋ : ∀ H : Submodule F V, H ∈ ℋ ↔ H ≤ M ∧ Module.finrank F H = k) :
    #(subspaceShadow F V k ℋ) = qBinom (Nat.card F) m₀ (k - 1) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  classical
  have heq :
      subspaceShadow F V k ℋ =
        Finset.univ.filter (fun G : Submodule F V ↦ G ≤ M ∧ Module.finrank F G = k - 1) := by
    ext G
    simp only [mem_subspaceShadow_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hGdim, H, hH, hGH⟩ ↦ ⟨hGH.trans ((hℋ H).mp hH).1, hGdim⟩,
      fun ⟨hGM, hGdim⟩ ↦ ⟨hk, hGdim, ?_⟩⟩
    obtain ⟨H, hGH, hHM, hHdim⟩ :=
      exists_le_and_le_and_finrank_eq_of_le hGM (h := k) (by omega) (by omega)
    exact ⟨H, (hℋ H).mpr ⟨hHM, hHdim⟩, hGH⟩
  rw [heq, card_le_and_finrank_eq M (k - 1), hM, Nat.card_eq_fintype_card]

/-- Shadow/co-shadow unit inclusion: for $k \ge 1$, every $k$-uniform family $\mathcal{H}$ of
subspaces of $V$ satisfies $\mathcal{H} \subseteq \chi_{k - 1}(\partial_k(\mathcal{H}))$. -/
theorem subset_subspaceCoShadow_subspaceShadow {k : ℕ} (hk : 1 ≤ k)
    {ℋ : Finset (Submodule F V)}
    (hℋ : ∀ ⦃H : Submodule F V⦄, H ∈ ℋ → Module.finrank F H = k) :
    ℋ ⊆ subspaceCoShadow F V (k - 1) (subspaceShadow F V k ℋ) := by
  intro H hH
  rw [mem_subspaceCoShadow_iff, Nat.sub_add_cancel hk]
  exact ⟨hℋ hH, fun G hGH hGdim ↦ mem_subspaceShadow_iff.mpr ⟨hk, hGdim, H, hH, hGH⟩⟩

end SubspaceShadows

section AlgebraicAndCombinatorialHelpers

private lemma mul_realQBinom_two {q : ℝ} (hq : 1 < q) (m : ℝ) :
    q * (q + 1) * realQBinom q m 2 = realQBinom q m 1 * (realQBinom q m 1 - 1) := by
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hqm1 : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
  have hstep := mul_realQBinom_succ hq m 1
  have hpow : q * q ^ (m - (1 : ℕ)) = q ^ m := by
    calc q * q ^ (m - (1 : ℕ))
        = q ^ (1 : ℝ) * q ^ (m - (1 : ℕ)) := by rw [Real.rpow_one]
      _ = q ^ m := by
        rw [← Real.rpow_add hqpos]
        congr 1
        push_cast
        ring
  have h1 : (q - 1) * realQBinom q m 1 = q ^ m - 1 := by
    rw [realQBinom_one_right, mul_div_cancel₀ _ hqm1]
  apply mul_left_cancel₀ hqm1
  calc (q - 1) * (q * (q + 1) * realQBinom q m 2)
      = q * ((q ^ (1 + 1) - 1) * realQBinom q m 2) := by ring
    _ = q * ((q ^ (m - (1 : ℕ)) - 1) * realQBinom q m 1) := by rw [hstep]
    _ = (q * q ^ (m - (1 : ℕ)) - q) * realQBinom q m 1 := by ring
    _ = ((q ^ m - 1) - (q - 1)) * realQBinom q m 1 := by rw [hpow]; ring
    _ = ((q - 1) * realQBinom q m 1 - (q - 1)) * realQBinom q m 1 := by rw [h1]
    _ = (q - 1) * (realQBinom q m 1 * (realQBinom q m 1 - 1)) := by ring

private lemma natCast_qBinom_one_mul_sub_one {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    ((qBinom q n 1 : ℕ) : ℝ) * ((q : ℝ) - 1) = (q : ℝ) ^ n - 1 := by
  have hnat := qBinom_one_right_mul_sub_one q n
  have h1 : 1 ≤ q := by omega
  have hpow : 1 ≤ q ^ n := Nat.one_le_pow n q h1
  have hcast : ((qBinom q n 1 * (q - 1) : ℕ) : ℝ) = ((q ^ n - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one] at hcast
  exact hcast

private lemma card_sigma_erase {α : Type*} [DecidableEq α] (s : Finset α) :
    #(s.sigma fun x ↦ s.erase x) = #s * (#s - 1) := by
  rw [Finset.card_sigma, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun x hx ↦ Finset.card_erase_of_mem hx

end AlgebraicAndCombinatorialHelpers

section ChowdhuryPatkos

universe u v

variable {F : Type u} [DivisionRing F] [Finite F]

private lemma two_le_natCard : 2 ≤ Nat.card F :=
  Finite.one_lt_card

private lemma one_lt_natCard_real : (1 : ℝ) < (Nat.card F : ℝ) := by
  exact_mod_cast (Finite.one_lt_card (α := F))

section FixedSpace

variable {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private def submoduleOfLinesClosed (ℋ : Finset (Submodule F V))
    (hℋ : ∀ ⦃H : Submodule F V⦄, H ∈ ℋ → Module.finrank F H = 1)
    (hclosed : ∀ ⦃L₁ : Submodule F V⦄, L₁ ∈ ℋ → ∀ ⦃L₂ : Submodule F V⦄, L₂ ∈ ℋ →
      L₁ ≠ L₂ → L₁ ⊔ L₂ ∈ subspaceCoShadow F V 1 ℋ) : Submodule F V where
  carrier := {v : V | v = 0 ∨ (F ∙ v) ∈ ℋ}
  zero_mem' := Or.inl rfl
  add_mem' {u v} hu hv := by
    rcases hu with rfl | huℋ
    · simpa using hv
    rcases hv with rfl | hvℋ
    · simpa using Or.inr huℋ
    rcases eq_or_ne (u + v) 0 with huv0 | huv0
    · exact Or.inl huv0
    right
    have huv_dim : Module.finrank F (F ∙ (u + v)) = 1 := finrank_span_singleton huv0
    by_cases hsame : (F ∙ u) = (F ∙ v)
    · have huv_mem : u + v ∈ (F ∙ u) :=
        add_mem (mem_span_singleton_self u) (hsame ▸ mem_span_singleton_self v)
      have huv_le : (F ∙ (u + v)) ≤ (F ∙ u) :=
        span_le.mpr (Set.singleton_subset_iff.mpr huv_mem)
      have heq : (F ∙ (u + v)) = (F ∙ u) :=
        eq_of_le_of_finrank_eq huv_le (huv_dim.trans (hℋ huℋ).symm)
      exact heq ▸ huℋ
    · have hsup_mem : (F ∙ u) ⊔ (F ∙ v) ∈ subspaceCoShadow F V 1 ℋ :=
        hclosed huℋ hvℋ hsame
      have huv_le : (F ∙ (u + v)) ≤ (F ∙ u) ⊔ (F ∙ v) :=
        span_le.mpr (Set.singleton_subset_iff.mpr
          (add_mem (mem_sup_left (mem_span_singleton_self u))
            (mem_sup_right (mem_span_singleton_self v))))
      exact (mem_subspaceCoShadow_iff.mp hsup_mem).2 huv_le huv_dim
  smul_mem' c {v} hv := by
    rcases eq_or_ne c 0 with rfl | hc
    · exact Or.inl (zero_smul F v)
    rcases hv with rfl | hvℋ
    · exact Or.inl (smul_zero c)
    · exact Or.inr ((span_singleton_smul_eq_of_ne (v := v) hc).symm ▸ hvℋ)

private lemma mem_iff_le_submoduleOfLinesClosed {ℋ : Finset (Submodule F V)}
    (hℋ : ∀ ⦃H : Submodule F V⦄, H ∈ ℋ → Module.finrank F H = 1)
    (hclosed : ∀ ⦃L₁ : Submodule F V⦄, L₁ ∈ ℋ → ∀ ⦃L₂ : Submodule F V⦄, L₂ ∈ ℋ →
      L₁ ≠ L₂ → L₁ ⊔ L₂ ∈ subspaceCoShadow F V 1 ℋ)
    (H : Submodule F V) :
    H ∈ ℋ ↔ H ≤ submoduleOfLinesClosed ℋ hℋ hclosed ∧ Module.finrank F H = 1 := by
  let M := submoduleOfLinesClosed ℋ hℋ hclosed
  refine ⟨fun hH ↦ ⟨fun v hvH ↦ ?_, hℋ hH⟩, fun ⟨hHM, hHdim⟩ ↦ ?_⟩
  · rcases eq_or_ne v 0 with rfl | hv0
    · exact Or.inl rfl
    · have hle : (F ∙ v) ≤ H := span_le.mpr (Set.singleton_subset_iff.mpr hvH)
      have heq : (F ∙ v) = H :=
        eq_of_le_of_finrank_eq hle ((finrank_span_singleton hv0).trans (hℋ hH).symm)
      exact Or.inr (heq.symm ▸ hH)
  · have hne : H ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hHdim
      omega
    obtain ⟨v, hvH, hv0⟩ := H.ne_bot_iff.mp hne
    have hle : (F ∙ v) ≤ H := span_le.mpr (Set.singleton_subset_iff.mpr hvH)
    have heq : (F ∙ v) = H :=
      eq_of_le_of_finrank_eq hle ((finrank_span_singleton hv0).trans hHdim.symm)
    rcases hHM hvH with rfl | hvℋ
    · exact absurd rfl hv0
    · exact heq ▸ hvℋ

private lemma chowdhury_patkos_base {ℋ : Finset (Submodule F V)}
    (hℋ : ∀ ⦃H : Submodule F V⦄, H ∈ ℋ → Module.finrank F H = 1) {m : ℝ} (hm : (1 : ℝ) ≤ m)
    (hcard : (#ℋ : ℝ) = realQBinom (Nat.card F) m 1) :
    (#(subspaceCoShadow F V 1 ℋ) : ℝ) ≤ realQBinom (Nat.card F) m 2 ∧
      ((#(subspaceCoShadow F V 1 ℋ) : ℝ) = realQBinom (Nat.card F) m 2 ↔
        ∃ (M : Submodule F V) (m₀ : ℕ),
          1 ≤ m₀ ∧ (m₀ : ℝ) = m ∧ Module.finrank F M = m₀ ∧
            ∀ H : Submodule F V, H ∈ ℋ ↔ H ≤ M ∧ Module.finrank F H = 1) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  classical
  let q : ℕ := Nat.card F
  have hq2 : 2 ≤ q := two_le_natCard
  have hq1 : (1 : ℝ) < (q : ℝ) := one_lt_natCard_real
  have hℋ_ge_one : 1 ≤ #ℋ := by
    have h1 : (1 : ℝ) ≤ (#ℋ : ℝ) := by
      rw [hcard, ← realQBinom_self hq1 1]
      exact (realQBinom_le_iff_le hq1 le_rfl (by norm_num) (by norm_num; linarith)).mpr
        (by simpa using hm)
    exact_mod_cast h1
  let 𝒞 := subspaceCoShadow F V 1 ℋ
  let linesOf : Submodule F V → Finset (Submodule F V) := fun T ↦ ℋ.filter (· ≤ T)
  let pairsOf : Submodule F V → Finset (Σ _ : Submodule F V, Submodule F V) :=
    fun T ↦ (linesOf T).sigma fun L₁ ↦ (linesOf T).erase L₁
  let allPairs : Finset (Σ _ : Submodule F V, Submodule F V) :=
    ℋ.sigma fun L₁ ↦ ℋ.erase L₁
  have hsub : 𝒞.biUnion pairsOf ⊆ allPairs := by
    intro p hp
    simp only [Finset.mem_biUnion, pairsOf, linesOf, allPairs, Finset.mem_sigma,
      Finset.mem_erase, Finset.mem_filter] at hp ⊢
    obtain ⟨T, -, ⟨hL₁, -⟩, hne, hL₂, -⟩ := hp
    exact ⟨hL₁, hne, hL₂⟩
  have hdisj : (𝒞 : Set (Submodule F V)).PairwiseDisjoint pairsOf := by
    intro T₁ hT₁ T₂ hT₂ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    simp only [pairsOf, linesOf, Finset.mem_sigma, Finset.mem_erase,
      Finset.mem_filter] at hp₁ hp₂
    have hnot : ¬ p.2 ≤ p.1 := fun hle ↦
      hp₁.2.1 (eq_of_le_of_finrank_eq hle ((hℋ hp₁.2.2.1).trans (hℋ hp₁.1.1).symm))
    have hsup₁ : p.1 ⊔ p.2 = T₁ :=
      sup_eq_of_le_of_finrank_one_of_not_le hp₁.1.2 hp₁.2.2.2 (hℋ hp₁.2.2.1)
        ((mem_subspaceCoShadow_iff.mp hT₁).1.trans (by rw [hℋ hp₁.1.1])) hnot
    have hsup₂ : p.1 ⊔ p.2 = T₂ :=
      sup_eq_of_le_of_finrank_one_of_not_le hp₂.1.2 hp₂.2.2.2 (hℋ hp₂.2.2.1)
        ((mem_subspaceCoShadow_iff.mp hT₂).1.trans (by rw [hℋ hp₂.1.1])) hnot
    exact hne (hsup₁.symm.trans hsup₂)
  have hcard_lines (T : Submodule F V) (hT : T ∈ 𝒞) : #(linesOf T) = q + 1 := by
    have hT_iff := mem_subspaceCoShadow_iff.mp hT
    have heq : linesOf T =
        Finset.univ.filter (fun L : Submodule F V ↦ L ≤ T ∧ Module.finrank F L = 1) := by
      ext L
      simp only [linesOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hL, hLT⟩ ↦ ⟨hLT, hℋ hL⟩, fun ⟨hLT, hLdim⟩ ↦ ⟨hT_iff.2 hLT hLdim, hLT⟩⟩
    have hq21 : qBinom q 2 1 = q + 1 := by
      rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
        add_comm]
    rw [heq, card_le_and_finrank_eq T 1, hT_iff.1, ← Nat.card_eq_fintype_card, hq21]
  have hcard_biUnion : #(𝒞.biUnion pairsOf) = #𝒞 * ((q + 1) * q) := by
    rw [Finset.card_biUnion hdisj, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [card_sigma_erase, hcard_lines T hT, Nat.add_sub_cancel]
  have hcard_allPairs : #allPairs = #ℋ * (#ℋ - 1) := card_sigma_erase ℋ
  have hnat_le : #𝒞 * ((q + 1) * q) ≤ #ℋ * (#ℋ - 1) := by
    rw [← hcard_biUnion, ← hcard_allPairs]
    exact Finset.card_le_card hsub
  have hpos_fac : (0 : ℝ) < (q : ℝ) * ((q : ℝ) + 1) := by positivity
  have hreal_rhs : ((#ℋ * (#ℋ - 1) : ℕ) : ℝ) = (q : ℝ) * ((q : ℝ) + 1) * realQBinom q m 2 := by
    rw [Nat.cast_mul, Nat.cast_sub hℋ_ge_one, Nat.cast_one, hcard, ← mul_realQBinom_two hq1 m]
  have hreal_lhs : ((#𝒞 * ((q + 1) * q) : ℕ) : ℝ) = (q : ℝ) * ((q : ℝ) + 1) * (#𝒞 : ℝ) := by
    push_cast
    ring
  have hub : (#𝒞 : ℝ) ≤ realQBinom q m 2 := by
    have hcast : ((#𝒞 * ((q + 1) * q) : ℕ) : ℝ) ≤ ((#ℋ * (#ℋ - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat_le
    rw [hreal_lhs, hreal_rhs] at hcast
    exact le_of_mul_le_mul_left hcast hpos_fac
  refine ⟨hub, ⟨fun heq_real ↦ ?_, ?_⟩⟩
  · have hnat_eq : #(𝒞.biUnion pairsOf) = #allPairs := by
      rw [hcard_biUnion, hcard_allPairs]
      have hcast_eq : ((#𝒞 * ((q + 1) * q) : ℕ) : ℝ) = ((#ℋ * (#ℋ - 1) : ℕ) : ℝ) := by
        rw [hreal_lhs, hreal_rhs, heq_real]
      exact_mod_cast hcast_eq
    have hset_eq : 𝒞.biUnion pairsOf = allPairs :=
      Finset.eq_of_subset_of_card_le hsub hnat_eq.ge
    have hclosed : ∀ ⦃L₁ : Submodule F V⦄, L₁ ∈ ℋ → ∀ ⦃L₂ : Submodule F V⦄, L₂ ∈ ℋ →
        L₁ ≠ L₂ → L₁ ⊔ L₂ ∈ 𝒞 := by
      intro L₁ hL₁ L₂ hL₂ hne
      have hp : (⟨L₁, L₂⟩ : Σ _ : Submodule F V, Submodule F V) ∈ allPairs := by
        simp [allPairs, hL₁, hL₂, hne.symm]
      rw [← hset_eq, Finset.mem_biUnion] at hp
      obtain ⟨T, hT, hpT⟩ := hp
      simp only [pairsOf, linesOf, Finset.mem_sigma, Finset.mem_erase, Finset.mem_filter] at hpT
      have hnot : ¬ L₂ ≤ L₁ := fun hle ↦
        hne (eq_of_le_of_finrank_eq hle ((hℋ hL₂).trans (hℋ hL₁).symm)).symm
      have hsup : L₁ ⊔ L₂ = T :=
        sup_eq_of_le_of_finrank_one_of_not_le hpT.1.2 hpT.2.2.2 (hℋ hL₂)
          ((mem_subspaceCoShadow_iff.mp hT).1.trans (by rw [hℋ hL₁])) hnot
      exact hsup ▸ hT
    let M := submoduleOfLinesClosed ℋ hℋ hclosed
    let m₀ := Module.finrank F M
    have hM_iff := mem_iff_le_submoduleOfLinesClosed hℋ hclosed
    have hℋ_eq_filter :
        ℋ = Finset.univ.filter (fun H : Submodule F V ↦ H ≤ M ∧ Module.finrank F H = 1) := by
      ext H
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hM_iff H
    have hcard_q : #ℋ = qBinom q m₀ 1 := by
      rw [hℋ_eq_filter, card_le_and_finrank_eq M 1, ← Nat.card_eq_fintype_card]
    have hm₀_ge : 1 ≤ m₀ := by
      by_contra hlt
      have hm₀0 : m₀ = 0 := by omega
      rw [hm₀0, qBinom_zero_left_succ] at hcard_q
      omega
    have hm_eq : m = (m₀ : ℝ) := by
      refine (realQBinom_eq_natCast_iff hq2 le_rfl hm₀_ge (by norm_num; linarith)).mp ?_
      rw [← hcard, hcard_q]
    exact ⟨M, m₀, hm₀_ge, hm_eq.symm, rfl, hM_iff⟩
  · rintro ⟨M, m₀, -, rfl, hMdim, hM_iff⟩
    rw [card_subspaceCoShadow_of_eq_le le_rfl hMdim hM_iff, realQBinom_natCast_both hq2]

private lemma card_quotient_family_and_coShadow_le {r : ℕ}
    {ℋ : Finset (Submodule F V)}
    (hℋ : ∀ ⦃H : Submodule F V⦄, H ∈ ℋ → Module.finrank F H = r + 1)
    {L : Submodule F V} (hL : Module.finrank F L = 1)
    [DecidablePred (L ≤ ·)] [DecidableEq (Submodule F (V ⧸ L))] :
    let ℋ_L := ℋ.filter (L ≤ ·)
    let ℋ'_L := ℋ_L.image (map L.mkQ)
    let 𝒞_L := (subspaceCoShadow F V (r + 1) ℋ).filter (L ≤ ·)
    #ℋ'_L = #ℋ_L ∧
      (∀ ⦃P : Submodule F (V ⧸ L)⦄, P ∈ ℋ'_L → Module.finrank F P = r) ∧
      (∀ P : Submodule F (V ⧸ L), P ∈ ℋ'_L ↔ P.comap L.mkQ ∈ ℋ) ∧
      (∀ ⦃T : Submodule F V⦄, T ∈ 𝒞_L →
        T.map L.mkQ ∈ subspaceCoShadow F (V ⧸ L) r ℋ'_L) ∧
      #𝒞_L ≤ #(subspaceCoShadow F (V ⧸ L) r ℋ'_L) := by
  classical
  intro ℋ_L ℋ'_L 𝒞_L
  have hinj : Set.InjOn (map L.mkQ) {A : Submodule F V | L ≤ A} := by
    intro A₁ hA₁ A₂ hA₂ heq
    have h₁ : (A₁.map L.mkQ).comap L.mkQ = A₁ :=
      (comap_map_mkQ L A₁).trans (sup_eq_right.mpr hA₁)
    have h₂ : (A₂.map L.mkQ).comap L.mkQ = A₂ :=
      (comap_map_mkQ L A₂).trans (sup_eq_right.mpr hA₂)
    rw [← h₁, ← h₂, heq]
  have hcard_ℋ' : #ℋ'_L = #ℋ_L :=
    Finset.card_image_of_injOn (hinj.mono fun A hA ↦ (Finset.mem_filter.mp hA).2)
  have hunif_ℋ' : ∀ ⦃P : Submodule F (V ⧸ L)⦄, P ∈ ℋ'_L → Module.finrank F P = r := by
    intro P hP
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hHmem, hLH⟩ := Finset.mem_filter.mp hH
    have hdim := finrank_map_mkQ_add_of_le hLH
    rw [hL, hℋ hHmem] at hdim
    omega
  have hmem_ℋ' (P : Submodule F (V ⧸ L)) : P ∈ ℋ'_L ↔ P.comap L.mkQ ∈ ℋ := by
    refine ⟨fun hP ↦ ?_, fun hcomap ↦ ?_⟩
    · obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨hHmem, hLH⟩ := Finset.mem_filter.mp hH
      rwa [comap_map_mkQ, sup_eq_right.mpr hLH]
    · refine Finset.mem_image.mpr ⟨P.comap L.mkQ, ?_, map_comap_eq_self (by simp)⟩
      exact Finset.mem_filter.mpr ⟨hcomap, le_comap_mkQ L P⟩
  have hmap_𝒞 : ∀ ⦃T : Submodule F V⦄, T ∈ 𝒞_L →
      T.map L.mkQ ∈ subspaceCoShadow F (V ⧸ L) r ℋ'_L := by
    intro T hT
    obtain ⟨hTmem, hLT⟩ := Finset.mem_filter.mp hT
    obtain ⟨hTdim, hTsub⟩ := mem_subspaceCoShadow_iff.mp hTmem
    rw [mem_subspaceCoShadow_iff]
    refine ⟨?_, fun P hPT hPdim ↦ ?_⟩
    · have hdim := finrank_map_mkQ_add_of_le hLT
      rw [hL, hTdim] at hdim
      omega
    · rw [hmem_ℋ']
      have hLP_le_T : P.comap L.mkQ ≤ T := by
        calc P.comap L.mkQ ≤ (T.map L.mkQ).comap L.mkQ := comap_mono hPT
          _ = T := (comap_map_mkQ L T).trans (sup_eq_right.mpr hLT)
      have hLP_dim : Module.finrank F ↥(P.comap L.mkQ) = r + 1 := by
        rw [finrank_comap_mkQ, hPdim, hL]
      exact hTsub hLP_le_T hLP_dim
  have hcard_𝒞 : #𝒞_L ≤ #(subspaceCoShadow F (V ⧸ L) r ℋ'_L) := by
    rw [← Finset.card_image_of_injOn (s := 𝒞_L) (f := map L.mkQ)
      (hinj.mono fun T hT ↦ (Finset.mem_filter.mp hT).2)]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr fun T hT ↦ hmap_𝒞 hT)
  exact ⟨hcard_ℋ', hunif_ℋ', hmem_ℋ', hmap_𝒞, hcard_𝒞⟩

private lemma card_disjoint_fibers_not_le [Fintype V] [DecidableEq (Submodule F V)]
    {r : ℕ} {ℋ : Finset (Submodule F V)} {L : Submodule F V} (hL : Module.finrank F L = 1)
    [DecidablePred (L ≤ ·)]
    [∀ T : Submodule F V, DecidablePred fun H : Submodule F V ↦
      H ≤ T ∧ Module.finrank F H = r + 1 ∧ ¬ L ≤ H] :
    let k := r + 1
    let 𝒞_L := (subspaceCoShadow F V k ℋ).filter (L ≤ ·)
    let fiber : Submodule F V → Finset (Submodule F V) := fun T ↦
      Finset.univ.filter (fun H : Submodule F V ↦ H ≤ T ∧ Module.finrank F H = k ∧ ¬ L ≤ H)
    𝒞_L.biUnion fiber ⊆ ℋ \ ℋ.filter (L ≤ ·) ∧
      #(𝒞_L.biUnion fiber) = #𝒞_L * Nat.card F ^ k := by
  cases nonempty_fintype F
  intro k 𝒞_L fiber
  have hsub : 𝒞_L.biUnion fiber ⊆ ℋ \ ℋ.filter (L ≤ ·) := by
    intro H hH
    simp only [Finset.mem_biUnion, fiber, 𝒞_L, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff] at hH ⊢
    obtain ⟨T, ⟨hTmem, -⟩, hHT, hHdim, hnotL⟩ := hH
    have hHℋ : H ∈ ℋ := (mem_subspaceCoShadow_iff.mp hTmem).2 hHT hHdim
    exact ⟨hHℋ, fun ⟨_, hLH⟩ ↦ hnotL hLH⟩
  have hdisj : (𝒞_L : Set (Submodule F V)).PairwiseDisjoint fiber := by
    intro T₁ hT₁ T₂ hT₂ hne
    refine Finset.disjoint_left.mpr fun H hH₁ hH₂ ↦ ?_
    rcases Finset.mem_filter.mp hT₁ with ⟨hT₁mem, hLT₁⟩
    rcases Finset.mem_filter.mp hT₂ with ⟨hT₂mem, hLT₂⟩
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hH₁ hH₂
    have hsup₁ : H ⊔ L = T₁ :=
      sup_eq_of_le_of_finrank_one_of_not_le hH₁.1 hLT₁ hL
        ((mem_subspaceCoShadow_iff.mp hT₁mem).1.trans (by rw [hH₁.2.1])) hH₁.2.2
    have hsup₂ : H ⊔ L = T₂ :=
      sup_eq_of_le_of_finrank_one_of_not_le hH₂.1 hLT₂ hL
        ((mem_subspaceCoShadow_iff.mp hT₂mem).1.trans (by rw [hH₂.2.1])) hH₂.2.2
    exact hne (hsup₁.symm.trans hsup₂)
  refine ⟨hsub, ?_⟩
  rw [Finset.card_biUnion hdisj, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  classical
  simp only [𝒞_L, Finset.mem_filter] at hT
  have hTdim : Module.finrank F T = k + 1 := (mem_subspaceCoShadow_iff.mp hT.1).1
  let allK := Finset.univ.filter (fun H : Submodule F V ↦ H ≤ T ∧ Module.finrank F H = k)
  have hsplit := Finset.card_filter_add_card_filter_not (s := allK) (p := (L ≤ ·))
  have heq_pos :
      allK.filter (L ≤ ·) =
        Finset.univ.filter (fun H : Submodule F V ↦
          L ≤ H ∧ H ≤ T ∧ Module.finrank F H = Module.finrank F L + r) := by
    ext H
    simp only [allK, Finset.mem_filter, Finset.mem_univ, true_and, hL]
    exact ⟨fun ⟨⟨hHT, hHdim⟩, hLH⟩ ↦ ⟨hLH, hHT, by omega⟩,
      fun ⟨hLH, hHT, hHdim⟩ ↦ ⟨⟨hHT, by omega⟩, hLH⟩⟩
  have heq_neg : allK.filter (fun H ↦ ¬ L ≤ H) = fiber T := by
    ext H
    simp only [allK, fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [heq_pos, heq_neg, card_le_and_le_and_finrank_eq hT.2 r, card_le_and_finrank_eq T k,
    hTdim, hL, Nat.add_sub_cancel, ← Nat.card_eq_fintype_card] at hsplit
  have hpascal : qBinom (Nat.card F) (k + 1) k =
      Nat.card F ^ k + qBinom (Nat.card F) k r := by
    change qBinom (Nat.card F) (k + 1) (r + 1) =
      Nat.card F ^ (r + 1) + qBinom (Nat.card F) k r
    rw [qBinom_succ_succ, show qBinom (Nat.card F) k (r + 1) = 1 from qBinom_self _ k, mul_one]
  omega

end FixedSpace

private lemma sum_card_filter_lines_le {V : Type v} [AddCommGroup V] [Module F V] [Fintype V]
    [DecidablePred fun L : Submodule F V ↦ Module.finrank F L = 1]
    [∀ L : Submodule F V, DecidablePred (L ≤ ·)]
    {d : ℕ} {𝒮 : Finset (Submodule F V)}
    (h𝒮 : ∀ ⦃A : Submodule F V⦄, A ∈ 𝒮 → Module.finrank F A = d) :
    ∑ L ∈ Finset.univ.filter (fun L : Submodule F V ↦ Module.finrank F L = 1),
      #(𝒮.filter (L ≤ ·)) = qBinom (Nat.card F) d 1 * #𝒮 := by
  cases nonempty_fintype F
  classical
  let ℒ := Finset.univ.filter (fun L : Submodule F V ↦ Module.finrank F L = 1)
  calc ∑ L ∈ ℒ, #(𝒮.filter (L ≤ ·))
      = ∑ L ∈ ℒ, ∑ A ∈ 𝒮, if L ≤ A then 1 else 0 := by
        refine Finset.sum_congr rfl fun L _ ↦ ?_
        rw [Finset.sum_boole, Nat.cast_id]
    _ = ∑ A ∈ 𝒮, ∑ L ∈ ℒ, if L ≤ A then 1 else 0 := Finset.sum_comm
    _ = ∑ A ∈ 𝒮, #(ℒ.filter (· ≤ A)) := by
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        rw [Finset.sum_boole, Nat.cast_id]
    _ = ∑ A ∈ 𝒮, qBinom (Nat.card F) d 1 := by
        refine Finset.sum_congr rfl fun A hA ↦ ?_
        have heq : ℒ.filter (· ≤ A) =
            Finset.univ.filter (fun L : Submodule F V ↦ L ≤ A ∧ Module.finrank F L = 1) := by
          ext L
          simp [ℒ, and_comm]
        rw [heq, card_le_and_finrank_eq A 1, h𝒮 hA, Nat.card_eq_fintype_card]
    _ = qBinom (Nat.card F) d 1 * #𝒮 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma pointwise_line_ineq_of_gt {V : Type v} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {r : ℕ} {ℋ : Finset (Submodule F V)}
    {m : ℝ} (hm_gt : ((r + 1 : ℕ) : ℝ) < m)
    (hcard : (#ℋ : ℝ) = realQBinom (Nat.card F) m (r + 1))
    {L : Submodule F V} (hL : Module.finrank F L = 1) [DecidablePred (L ≤ ·)]
    (hh_gt : realQBinom (Nat.card F) (m - 1) r < (#(ℋ.filter (L ≤ ·)) : ℝ)) :
    let q : ℝ := Nat.card F
    let k : ℕ := r + 1
    (q ^ k - 1) * (#((subspaceCoShadow F V k ℋ).filter (L ≤ ·)) : ℝ) <
      (q ^ (m - k) - 1) * (#(ℋ.filter (L ≤ ·)) : ℝ) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F; cases nonempty_fintype V; classical
  intro q k
  set h_L : ℕ := #(ℋ.filter (L ≤ ·))
  set c_L : ℕ := #((subspaceCoShadow F V k ℋ).filter (L ≤ ·))
  have hq1 : 1 < q := one_lt_natCard_real
  have hqk_pos : 0 < q ^ k - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (Nat.succ_ne_zero r))
  have hfib := card_disjoint_fibers_not_le (ℋ := ℋ) (r := r) hL
  have hfib_le : c_L * Nat.card F ^ k ≤ #ℋ - h_L := by
    have hs : #(ℋ \ ℋ.filter (L ≤ ·)) = #ℋ - h_L := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset (L ≤ ·) ℋ)]
    rw [← hs, ← hfib.2]; exact Finset.card_le_card hfib.1
  have hpow_mul_le : q ^ k * (c_L : ℝ) ≤ (#ℋ : ℝ) - (h_L : ℝ) := by
    have hcast : ((c_L * Nat.card F ^ k : ℕ) : ℝ) ≤ ((#ℋ - h_L : ℕ) : ℝ) := by
      exact_mod_cast hfib_le
    rw [Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (Finset.card_le_card (Finset.filter_subset (L ≤ ·) ℋ)), mul_comm] at hcast
    exact hcast
  have hc_lt : (c_L : ℝ) < realQBinom q (m - 1) k := by
    apply lt_of_mul_lt_mul_left _ (pow_pos (zero_lt_one.trans hq1) k).le
    calc q ^ k * (c_L : ℝ)
        ≤ (#ℋ : ℝ) - (h_L : ℝ) := hpow_mul_le
      _ < realQBinom q m k - realQBinom q (m - 1) r := by rw [hcard]; linarith
      _ = q ^ k * realQBinom q (m - 1) k := by linarith [realQBinom_succ hq1 m r]
  have hexp_eq : (m - 1) - (r : ℝ) = m - (k : ℝ) := by
    change (m - 1) - (r : ℝ) = m - ↑(r + 1); push_cast; ring
  have hqm_pos : 0 < q ^ (m - k) - 1 := sub_pos.mpr (Real.one_lt_rpow hq1 (sub_pos.mpr hm_gt))
  calc (q ^ k - 1) * (c_L : ℝ)
      < (q ^ k - 1) * realQBinom q (m - 1) k := mul_lt_mul_of_pos_left hc_lt hqk_pos
    _ = (q ^ ((m - 1) - r) - 1) * realQBinom q (m - 1) r := mul_realQBinom_succ hq1 (m - 1) r
    _ = (q ^ (m - k) - 1) * realQBinom q (m - 1) r := by rw [hexp_eq]
    _ < (q ^ (m - k) - 1) * (h_L : ℝ) := mul_lt_mul_of_pos_left hh_gt hqm_pos

private lemma pointwise_line_ineq {V : Type v} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {r : ℕ} (hr : 1 ≤ r)
    (ih_le : ∀ {W : Type v} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
      {ℋ' : Finset (Submodule F W)} {x : ℝ},
      (∀ ⦃P : Submodule F W⦄, P ∈ ℋ' → Module.finrank F P = r) →
      (r : ℝ) ≤ x → (#ℋ' : ℝ) = realQBinom (Nat.card F) x r →
      (#(subspaceCoShadow F W r ℋ') : ℝ) ≤ realQBinom (Nat.card F) x (r + 1))
    {ℋ : Finset (Submodule F V)}
    (hℋ : ∀ ⦃H : Submodule F V⦄, H ∈ ℋ → Module.finrank F H = r + 1)
    {m : ℝ} (hm_gt : ((r + 1 : ℕ) : ℝ) < m)
    (hcard : (#ℋ : ℝ) = realQBinom (Nat.card F) m (r + 1))
    {L : Submodule F V} (hL : Module.finrank F L = 1) [DecidablePred (L ≤ ·)] :
    let q : ℝ := Nat.card F
    let k : ℕ := r + 1
    let h_L : ℕ := #(ℋ.filter (L ≤ ·))
    let c_L : ℕ := #((subspaceCoShadow F V k ℋ).filter (L ≤ ·))
    (q ^ k - 1) * (c_L : ℝ) ≤ (q ^ (m - k) - 1) * (h_L : ℝ) ∧
      ((q ^ k - 1) * (c_L : ℝ) = (q ^ (m - k) - 1) * (h_L : ℝ) →
        h_L = 0 ∨
          ((h_L : ℝ) = realQBinom q (m - 1) r ∧
            (c_L : ℝ) = realQBinom q (m - 1) k)) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F; cases nonempty_fintype V; classical
  intro q k h_L c_L
  have hq1 : 1 < q := one_lt_natCard_real
  have hqk_pos : 0 < q ^ k - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (Nat.succ_ne_zero r))
  have hm_sub_r : (r : ℝ) < m - 1 := by push_cast at hm_gt; linarith
  rcases Nat.eq_zero_or_pos h_L with hh0 | hh_pos
  · have hc0 : c_L = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro T hT hLT
      have hT_iff := mem_subspaceCoShadow_iff.mp hT
      obtain ⟨H, hLH, hHT, hHdim⟩ := exists_le_and_le_and_finrank_eq_of_le hLT (h := k)
        (by rw [hL]; omega) (by rw [hT_iff.1]; omega)
      have hne : (ℋ.filter (L ≤ ·)).Nonempty :=
        ⟨H, Finset.mem_filter.mpr ⟨hT_iff.2 hHT hHdim, hLH⟩⟩
      exact absurd hh0 hne.card_pos.ne'
    rw [hh0, hc0, Nat.cast_zero, mul_zero, mul_zero]
    exact ⟨le_rfl, fun _ ↦ Or.inl rfl⟩
  · rcases le_or_gt (h_L : ℝ) (realQBinom q (m - 1) r) with hh_le | hh_gt
    · obtain ⟨x, hx_ge_sub, hx_eq⟩ := exists_realQBinom_eq hq1 hr (Nat.cast_nonneg h_L)
      have hr_sub_le_r : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      have hr_le_x : (r : ℝ) ≤ x := by
        rw [← realQBinom_le_iff_le hq1 hr hr_sub_le_r hx_ge_sub, realQBinom_self hq1 r, hx_eq]
        exact_mod_cast hh_pos
      have hx_le_m1 : x ≤ m - 1 := by
        rw [← realQBinom_le_iff_le hq1 hr hx_ge_sub (hr_sub_le_r.trans hm_sub_r.le), hx_eq]
        exact hh_le
      have hquot := card_quotient_family_and_coShadow_le hℋ hL
      let ℋ'_L := (ℋ.filter (L ≤ ·)).image (map L.mkQ)
      have hc_le_x : (c_L : ℝ) ≤ realQBinom q x k :=
        (Nat.cast_le.mpr hquot.2.2.2.2).trans
          (ih_le hquot.2.1 hr_le_x (by rw [hquot.1, hx_eq]))
      have hmul_step : (q ^ k - 1) * realQBinom q x k = (q ^ (x - r) - 1) * (h_L : ℝ) :=
        hx_eq ▸ mul_realQBinom_succ hq1 x r
      have hexp_le : x - (r : ℝ) ≤ m - (k : ℝ) := by
        change x - (r : ℝ) ≤ m - ↑(r + 1); push_cast; linarith
      have hh_pos_real : (0 : ℝ) < (h_L : ℝ) := Nat.cast_pos.mpr hh_pos
      have hineq : (q ^ k - 1) * (c_L : ℝ) ≤ (q ^ (m - k) - 1) * (h_L : ℝ) :=
        calc (q ^ k - 1) * (c_L : ℝ)
            ≤ (q ^ k - 1) * realQBinom q x k := mul_le_mul_of_nonneg_left hc_le_x hqk_pos.le
          _ = (q ^ (x - r) - 1) * (h_L : ℝ) := hmul_step
          _ ≤ (q ^ (m - k) - 1) * (h_L : ℝ) := mul_le_mul_of_nonneg_right
              (sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le hq1.le hexp_le) 1)
              hh_pos_real.le
      refine ⟨hineq, fun heq ↦ Or.inr ?_⟩
      have hxm1 : x = m - 1 := by
        by_contra hne
        have hexp_lt : x - (r : ℝ) < m - (k : ℝ) := by
          have := lt_of_le_of_ne hx_le_m1 hne
          change x - (r : ℝ) < m - ↑(r + 1); push_cast; linarith
        have hstrict : (q ^ k - 1) * (c_L : ℝ) < (q ^ (m - k) - 1) * (h_L : ℝ) :=
          calc (q ^ k - 1) * (c_L : ℝ)
              ≤ (q ^ k - 1) * realQBinom q x k := mul_le_mul_of_nonneg_left hc_le_x hqk_pos.le
            _ = (q ^ (x - r) - 1) * (h_L : ℝ) := hmul_step
            _ < (q ^ (m - k) - 1) * (h_L : ℝ) := mul_lt_mul_of_pos_right
                (sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt hq1 hexp_lt) 1) hh_pos_real
        exact hstrict.ne heq
      subst hxm1
      have hc_eq : (c_L : ℝ) = realQBinom q (m - 1) k := by
        apply mul_left_cancel₀ hqk_pos.ne'
        have hexp_eq : (m - 1) - (r : ℝ) = m - (k : ℝ) := by
          change (m - 1) - (r : ℝ) = m - ↑(r + 1); push_cast; ring
        rw [heq, hmul_step, hexp_eq]
      exact ⟨hx_eq.symm, hc_eq⟩
    · have hstrict := pointwise_line_ineq_of_gt hm_gt hcard hL hh_gt
      exact ⟨hstrict.le, fun heq ↦ absurd heq hstrict.ne⟩

private lemma eq_subspace_of_quotient_eq {V : Type v} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {r r₀ : ℕ} (hr : 1 ≤ r)
    {ℋ : Finset (Submodule F V)}
    (hℋ : ∀ ⦃H : Submodule F V⦄, H ∈ ℋ → Module.finrank F H = r + 1)
    {m : ℝ} (hm_gt : ((r + 1 : ℕ) : ℝ) < m)
    (hcard : (#ℋ : ℝ) = realQBinom (Nat.card F) m (r + 1))
    {L₁ : Submodule F V} (hL₁dim : Module.finrank F L₁ = 1) [DecidablePred (L₁ ≤ ·)]
    (hhL₁_eq : (#(ℋ.filter (L₁ ≤ ·)) : ℝ) = realQBinom (Nat.card F) (m - 1) r)
    (hcL₁_eq : (#((subspaceCoShadow F V (r + 1) ℋ).filter (L₁ ≤ ·)) : ℝ) =
      realQBinom (Nat.card F) (m - 1) (r + 1))
    {M' : Submodule F (V ⧸ L₁)} (hr₀_eq : (r₀ : ℝ) = m - 1) (hM'dim : Module.finrank F M' = r₀)
    (hM'_iff : ∀ P : Submodule F (V ⧸ L₁),
      P ∈ (ℋ.filter (L₁ ≤ ·)).image (map L₁.mkQ) ↔ P ≤ M' ∧ Module.finrank F P = r) :
    ∃ (M : Submodule F V) (m₀ : ℕ),
      r + 1 ≤ m₀ ∧ (m₀ : ℝ) = m ∧ Module.finrank F M = m₀ ∧
        ∀ H : Submodule F V, H ∈ ℋ ↔ H ≤ M ∧ Module.finrank F H = r + 1 := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F; cases nonempty_fintype V; classical
  let k : ℕ := r + 1
  let q_nat : ℕ := Nat.card F
  have hq2 : 2 ≤ q_nat := two_le_natCard
  let 𝒞 := subspaceCoShadow F V k ℋ
  let ℋ'_L₁ := (ℋ.filter (L₁ ≤ ·)).image (map L₁.mkQ)
  have hquot := card_quotient_family_and_coShadow_le hℋ hL₁dim
  let M : Submodule F V := M'.comap L₁.mkQ
  let m₀ : ℕ := r₀ + 1
  have hm₀_real : (m₀ : ℝ) = m := by push_cast [m₀]; linarith
  have hm₀_ge : k ≤ m₀ := (Nat.cast_lt.mp (hm₀_real.symm ▸ hm_gt : (k : ℝ) < (m₀ : ℝ))).le
  have hMdim : Module.finrank F M = m₀ := by rw [finrank_comap_mkQ, hM'dim, hL₁dim]
  have hT_le_M : ∀ ⦃T : Submodule F V⦄, T ∈ 𝒞.filter (L₁ ≤ ·) → T ≤ M := by
    intro T hT
    have hTmap := hquot.2.2.2.1 hT
    rw [mem_subspaceCoShadow_iff_of_forall_mem_iff hr hM'_iff] at hTmap
    calc T = (T.map L₁.mkQ).comap L₁.mkQ :=
          ((comap_map_mkQ L₁ T).trans (sup_eq_right.mpr (Finset.mem_filter.mp hT).2)).symm
      _ ≤ M'.comap L₁.mkQ := comap_mono hTmap.1
  have hfib := card_disjoint_fibers_not_le (ℋ := ℋ) (r := r) hL₁dim
  let fiber : Submodule F V → Finset (Submodule F V) := fun T ↦
    Finset.univ.filter (fun H : Submodule F V ↦ H ≤ T ∧ Module.finrank F H = k ∧ ¬ L₁ ≤ H)
  have hcL₁_nat : #(𝒞.filter (L₁ ≤ ·)) = qBinom q_nat r₀ k :=
    Nat.cast_injective (R := ℝ) (by rw [hcL₁_eq, ← hr₀_eq, realQBinom_natCast_both hq2])
  have hhL₁_nat : #(ℋ.filter (L₁ ≤ ·)) = qBinom q_nat r₀ r :=
    Nat.cast_injective (R := ℝ) (by rw [hhL₁_eq, ← hr₀_eq, realQBinom_natCast_both hq2])
  have hℋ_nat : #ℋ = qBinom q_nat m₀ k :=
    Nat.cast_injective (R := ℝ) (by rw [hcard, ← hm₀_real, realQBinom_natCast_both hq2])
  have hsdiff_eq : (𝒞.filter (L₁ ≤ ·)).biUnion fiber = ℋ \ ℋ.filter (L₁ ≤ ·) := by
    refine Finset.eq_of_subset_of_card_le hfib.1 ?_
    rw [hfib.2, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.filter_subset (L₁ ≤ ·) ℋ),
      hℋ_nat, hhL₁_nat, hcL₁_nat]
    change qBinom q_nat (r₀ + 1) (r + 1) - qBinom q_nat r₀ r ≤
      qBinom q_nat r₀ (r + 1) * q_nat ^ (r + 1)
    rw [qBinom_succ_succ, mul_comm]; omega
  have hℋ_le_M : ∀ ⦃H : Submodule F V⦄, H ∈ ℋ → H ≤ M := by
    intro H hH
    by_cases hL₁H : L₁ ≤ H
    · have hle' : H.map L₁.mkQ ≤ M' :=
        ((hM'_iff _).mp (Finset.mem_image.mpr ⟨H, Finset.mem_filter.mpr ⟨hH, hL₁H⟩, rfl⟩)).1
      calc H = (H.map L₁.mkQ).comap L₁.mkQ :=
            ((comap_map_mkQ L₁ H).trans (sup_eq_right.mpr hL₁H)).symm
        _ ≤ M'.comap L₁.mkQ := comap_mono hle'
    · have hsdiff_mem : H ∈ ℋ \ ℋ.filter (L₁ ≤ ·) :=
        Finset.mem_sdiff.mpr ⟨hH, fun hmem ↦ hL₁H (Finset.mem_filter.mp hmem).2⟩
      rw [← hsdiff_eq, Finset.mem_biUnion] at hsdiff_mem
      obtain ⟨T, hT, hHT⟩ := hsdiff_mem
      exact (Finset.mem_filter.mp hHT).2.1.trans (hT_le_M hT)
  have hℋ_eq_filter :
      ℋ = Finset.univ.filter (fun H : Submodule F V ↦ H ≤ M ∧ Module.finrank F H = k) := by
    refine Finset.eq_of_subset_of_card_le
      (fun H hH ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ H, hℋ_le_M hH, hℋ hH⟩) ?_
    rw [card_le_and_finrank_eq M k, hMdim, ← Nat.card_eq_fintype_card, hℋ_nat]
  refine ⟨M, m₀, hm₀_ge, hm₀_real, hMdim, fun H ↦ ?_⟩
  rw [hℋ_eq_filter]; simp [k]

private lemma chowdhury_patkos_step {V : Type v} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {r : ℕ} (hr : 1 ≤ r)
    (ih : ∀ {W : Type v} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
      {ℋ' : Finset (Submodule F W)} {x : ℝ},
      (∀ ⦃P : Submodule F W⦄, P ∈ ℋ' → Module.finrank F P = r) →
      (r : ℝ) ≤ x → (#ℋ' : ℝ) = realQBinom (Nat.card F) x r →
      (#(subspaceCoShadow F W r ℋ') : ℝ) ≤ realQBinom (Nat.card F) x (r + 1) ∧
        ((#(subspaceCoShadow F W r ℋ') : ℝ) = realQBinom (Nat.card F) x (r + 1) ↔
          ∃ (M' : Submodule F W) (r₀ : ℕ),
            r ≤ r₀ ∧ (r₀ : ℝ) = x ∧ Module.finrank F M' = r₀ ∧
              ∀ P : Submodule F W, P ∈ ℋ' ↔ P ≤ M' ∧ Module.finrank F P = r))
    {ℋ : Finset (Submodule F V)}
    (hℋ : ∀ ⦃H : Submodule F V⦄, H ∈ ℋ → Module.finrank F H = r + 1)
    {m : ℝ} (hm : ((r + 1 : ℕ) : ℝ) ≤ m)
    (hcard : (#ℋ : ℝ) = realQBinom (Nat.card F) m (r + 1)) :
    (#(subspaceCoShadow F V (r + 1) ℋ) : ℝ) ≤ realQBinom (Nat.card F) m (r + 2) ∧
      ((#(subspaceCoShadow F V (r + 1) ℋ) : ℝ) = realQBinom (Nat.card F) m (r + 2) ↔
        ∃ (M : Submodule F V) (m₀ : ℕ),
          r + 1 ≤ m₀ ∧ (m₀ : ℝ) = m ∧ Module.finrank F M = m₀ ∧
            ∀ H : Submodule F V, H ∈ ℋ ↔ H ≤ M ∧ Module.finrank F H = r + 1) := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F; cases nonempty_fintype V; classical
  let k : ℕ := r + 1
  have hk1 : 1 ≤ k := Nat.le_add_left 1 r
  let q_nat : ℕ := Nat.card F
  have hq2 : 2 ≤ q_nat := two_le_natCard
  have hq1 : (1 : ℝ) < (q_nat : ℝ) := one_lt_natCard_real
  rcases eq_or_lt_of_le hm with rfl | hm_gt
  · have hcard1 : #ℋ = 1 := by rw [realQBinom_self hq1 k] at hcard; exact_mod_cast hcard
    obtain ⟨M, rfl⟩ := Finset.card_eq_one.mp hcard1
    have hMdim : Module.finrank F M = k := hℋ (Finset.mem_singleton_self M)
    have hM_iff : ∀ H : Submodule F V, H ∈ ({M} : Finset (Submodule F V)) ↔
        H ≤ M ∧ Module.finrank F H = k := fun H ↦ by
      rw [Finset.mem_singleton]
      exact ⟨fun h ↦ ⟨h.le, h ▸ hMdim⟩,
        fun ⟨hle, hdim⟩ ↦ eq_of_le_of_finrank_eq hle (hdim.trans hMdim.symm)⟩
    have hco0 : #(subspaceCoShadow F V k {M}) = 0 := by
      rw [card_subspaceCoShadow_of_eq_le hk1 hMdim hM_iff]
      exact qBinom_eq_zero_of_lt q_nat (Nat.lt_succ_self k)
    have hrhs0 : realQBinom (q_nat : ℝ) (k : ℝ) (k + 1) = 0 := by
      simpa using realQBinom_self_sub_one hq1 (Nat.le_add_left 1 k)
    rw [hco0, Nat.cast_zero, hrhs0]
    exact ⟨le_rfl, ⟨fun _ ↦ ⟨M, k, le_rfl, rfl, hMdim, hM_iff⟩, fun _ ↦ rfl⟩⟩
  · let ℒ := Finset.univ.filter (fun L : Submodule F V ↦ Module.finrank F L = 1)
    let 𝒞 := subspaceCoShadow F V k ℋ
    have h𝒞_unif : ∀ ⦃T : Submodule F V⦄, T ∈ 𝒞 → Module.finrank F T = k + 1 :=
      fun _ hT ↦ (mem_subspaceCoShadow_iff.mp hT).1
    have hpt (L : Submodule F V) (hL : L ∈ ℒ) :=
      pointwise_line_ineq hr (fun hℋ' hx hcard' ↦ (ih hℋ' hx hcard').1) hℋ hm_gt hcard
        (Finset.mem_filter.mp hL).2
    have hsum_le :
        ∑ L ∈ ℒ, ((q_nat : ℝ) ^ k - 1) * (#(𝒞.filter (L ≤ ·)) : ℝ) ≤
          ∑ L ∈ ℒ, ((q_nat : ℝ) ^ (m - k) - 1) * (#(ℋ.filter (L ≤ ·)) : ℝ) :=
      Finset.sum_le_sum fun L hL ↦ (hpt L hL).1
    have hsum_𝒞 : (∑ L ∈ ℒ, (#(𝒞.filter (L ≤ ·)) : ℝ)) =
        ((qBinom q_nat (k + 1) 1 : ℕ) : ℝ) * (#𝒞 : ℝ) := by
      rw [← Nat.cast_sum, sum_card_filter_lines_le h𝒞_unif, Nat.cast_mul]
    have hsum_ℋ : (∑ L ∈ ℒ, (#(ℋ.filter (L ≤ ·)) : ℝ)) =
        ((qBinom q_nat k 1 : ℕ) : ℝ) * (#ℋ : ℝ) := by
      rw [← Nat.cast_sum, sum_card_filter_lines_le hℋ, Nat.cast_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_𝒞, hsum_ℋ] at hsum_le
    have hqm1_pos : (0 : ℝ) < (q_nat : ℝ) - 1 := sub_pos.mpr hq1
    have hqk_pos : (0 : ℝ) < (q_nat : ℝ) ^ k - 1 :=
      sub_pos.mpr (one_lt_pow₀ hq1 (Nat.succ_ne_zero r))
    have hqk1_pos : (0 : ℝ) < (q_nat : ℝ) ^ (k + 1) - 1 :=
      sub_pos.mpr (one_lt_pow₀ hq1 (Nat.succ_ne_zero k))
    have hlhs_id :
        (((q_nat : ℝ) ^ k - 1) * (((qBinom q_nat (k + 1) 1 : ℕ) : ℝ) * (#𝒞 : ℝ))) *
            ((q_nat : ℝ) - 1) =
          ((q_nat : ℝ) ^ k - 1) * (((q_nat : ℝ) ^ (k + 1) - 1) * (#𝒞 : ℝ)) := by
      have hq_k1 := natCast_qBinom_one_mul_sub_one hq2 (k + 1)
      linear_combination ((q_nat : ℝ) ^ k - 1) * (#𝒞 : ℝ) * hq_k1
    have hrhs_id :
        (((q_nat : ℝ) ^ (m - k) - 1) * (((qBinom q_nat k 1 : ℕ) : ℝ) * (#ℋ : ℝ))) *
            ((q_nat : ℝ) - 1) =
          ((q_nat : ℝ) ^ k - 1) *
            (((q_nat : ℝ) ^ (k + 1) - 1) * realQBinom (q_nat : ℝ) m (k + 1)) := by
      have hq_k := natCast_qBinom_one_mul_sub_one hq2 k
      have hstep := mul_realQBinom_succ hq1 m k
      rw [hcard]
      linear_combination ((q_nat : ℝ) ^ (m - k) - 1) * realQBinom (q_nat : ℝ) m k * hq_k -
        ((q_nat : ℝ) ^ k - 1) * hstep
    have hub : (#𝒞 : ℝ) ≤ realQBinom (q_nat : ℝ) m (k + 1) := by
      have hmul := mul_le_mul_of_nonneg_right hsum_le hqm1_pos.le
      rw [hlhs_id, hrhs_id] at hmul
      exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hmul hqk_pos) hqk1_pos
    refine ⟨hub, ⟨fun heq_real ↦ ?_, ?_⟩⟩
    · have hsum_eq :
          ∑ L ∈ ℒ, ((q_nat : ℝ) ^ k - 1) * (#(𝒞.filter (L ≤ ·)) : ℝ) =
            ∑ L ∈ ℒ, ((q_nat : ℝ) ^ (m - k) - 1) * (#(ℋ.filter (L ≤ ·)) : ℝ) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_𝒞, hsum_ℋ]
        apply mul_right_cancel₀ hqm1_pos.ne'
        rw [hlhs_id, hrhs_id, heq_real]
      have hpt_eq := (Finset.sum_eq_sum_iff_of_le fun L hL ↦ (hpt L hL).1).mp hsum_eq
      have hℋ_pos : 0 < #ℋ := by
        have h1 : (1 : ℝ) < (#ℋ : ℝ) := by
          rw [hcard, ← realQBinom_self hq1 k]
          exact (realQBinom_lt_iff_lt hq1 hk1 (by exact_mod_cast Nat.sub_le k 1)
            ((by exact_mod_cast Nat.sub_le k 1 : ((k - 1 : ℕ) : ℝ) ≤ k).trans hm_gt.le)).mpr hm_gt
        exact_mod_cast (zero_lt_one.trans h1)
      obtain ⟨H₀, hH₀⟩ := Finset.card_pos.mp hℋ_pos
      obtain ⟨L₁, hL₁H₀, hL₁dim⟩ := exists_le_and_finrank_eq H₀ (h := 1) (by rw [hℋ hH₀]; omega)
      have hL₁_mem : L₁ ∈ ℒ := Finset.mem_filter.mpr ⟨Finset.mem_univ L₁, hL₁dim⟩
      have hhL₁_pos : 0 < #(ℋ.filter (L₁ ≤ ·)) :=
        Finset.card_pos.mpr ⟨H₀, Finset.mem_filter.mpr ⟨hH₀, hL₁H₀⟩⟩
      rcases (hpt L₁ hL₁_mem).2 (hpt_eq L₁ hL₁_mem) with hh0 | ⟨hhL₁_eq, hcL₁_eq⟩
      · exact absurd hh0 hhL₁_pos.ne'
      have hquot := card_quotient_family_and_coShadow_le hℋ hL₁dim
      have hr_le_m1 : (r : ℝ) ≤ m - 1 := by push_cast at hm_gt; linarith
      have hih_L₁ := ih hquot.2.1 hr_le_m1 (by rw [hquot.1, hhL₁_eq])
      have hco_eq : (#(subspaceCoShadow F (V ⧸ L₁) r
            ((ℋ.filter (L₁ ≤ ·)).image (map L₁.mkQ))) : ℝ) =
          realQBinom (q_nat : ℝ) (m - 1) (r + 1) :=
        le_antisymm hih_L₁.1 (hcL₁_eq ▸ Nat.cast_le.mpr hquot.2.2.2.2)
      obtain ⟨M', r₀, -, hr₀_eq, hM'dim, hM'_iff⟩ := hih_L₁.2.mp hco_eq
      exact eq_subspace_of_quotient_eq hr hℋ hm_gt hcard hL₁dim hhL₁_eq hcL₁_eq hr₀_eq hM'dim
        hM'_iff
    · rintro ⟨M, m₀, -, rfl, hMdim, hM_iff⟩
      rw [card_subspaceCoShadow_of_eq_le hk1 hMdim hM_iff, realQBinom_natCast_both hq2]

private lemma chowdhury_patkos_combined {k : ℕ} (hk : 1 ≤ k) {V : Type v} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {ℋ : Finset (Submodule F V)} {m : ℝ}
    (hℋ : ∀ ⦃H : Submodule F V⦄, H ∈ ℋ → Module.finrank F H = k)
    (hm : (k : ℝ) ≤ m) (hcard : (#ℋ : ℝ) = realQBinom (Nat.card F) m k) :
    (#(subspaceCoShadow F V k ℋ) : ℝ) ≤ realQBinom (Nat.card F) m (k + 1) ∧
      ((#(subspaceCoShadow F V k ℋ) : ℝ) = realQBinom (Nat.card F) m (k + 1) ↔
        ∃ (M : Submodule F V) (m₀ : ℕ),
          k ≤ m₀ ∧ (m₀ : ℝ) = m ∧ Module.finrank F M = m₀ ∧
            ∀ H : Submodule F V, H ∈ ℋ ↔ H ≤ M ∧ Module.finrank F H = k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction d generalizing V m with
  | zero =>
    simpa using chowdhury_patkos_base hℋ (by simpa using hm) (by simpa using hcard)
  | succ d ih =>
    exact chowdhury_patkos_step (r := d + 1) (Nat.le_add_left 1 d)
      (fun hℋ' hx hcard' ↦ ih hℋ' hx hcard') hℋ hm hcard

variable {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Chowdhury–Patkós Co-Shadow Upper Bound**: in a finite-dimensional left vector space $V$ over a
finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$, for any $k \ge 1$, any
$k$-uniform family $\mathcal{H}$ of subspaces of $V$, and any real parameter $m \ge k$ satisfying
$|\mathcal{H}| = \binom{m}{k}_q$, the co-shadow obeys
$|\chi_k(\mathcal{H})| \le \binom{m}{k + 1}_q$. -/
theorem card_subspaceCoShadow_le_realQBinom {k : ℕ} (hk : 1 ≤ k)
    {ℋ : Finset (Submodule F V)}
    (hℋ : ∀ ⦃H : Submodule F V⦄, H ∈ ℋ → Module.finrank F H = k)
    {m : ℝ} (hm : (k : ℝ) ≤ m) (hcard : (#ℋ : ℝ) = realQBinom (Nat.card F) m k) :
    (#(subspaceCoShadow F V k ℋ) : ℝ) ≤ realQBinom (Nat.card F) m (k + 1) :=
  (chowdhury_patkos_combined hk hℋ hm hcard).1

/-- **Chowdhury–Patkós Equality Characterization**: in a finite-dimensional left vector space $V$
over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$, for $k \ge 1$, a
$k$-uniform family $\mathcal{H}$ of subspaces of $V$, and a real parameter $m \ge k$ with
$|\mathcal{H}| = \binom{m}{k}_q$, equality $|\chi_k(\mathcal{H})| = \binom{m}{k + 1}_q$ holds if
and only if $m = m_0$ for some natural number $m_0 \ge k$ and $\mathcal{H}$ is the family of all
$k$-dimensional subspaces contained in an $m_0$-dimensional subspace $M \le V$. -/
theorem card_subspaceCoShadow_eq_realQBinom_iff {k : ℕ} (hk : 1 ≤ k)
    {ℋ : Finset (Submodule F V)}
    (hℋ : ∀ ⦃H : Submodule F V⦄, H ∈ ℋ → Module.finrank F H = k)
    {m : ℝ} (hm : (k : ℝ) ≤ m) (hcard : (#ℋ : ℝ) = realQBinom (Nat.card F) m k) :
    (#(subspaceCoShadow F V k ℋ) : ℝ) = realQBinom (Nat.card F) m (k + 1) ↔
      ∃ (M : Submodule F V) (m₀ : ℕ),
        k ≤ m₀ ∧ (m₀ : ℝ) = m ∧ Module.finrank F M = m₀ ∧
          ∀ H : Submodule F V, H ∈ ℋ ↔ H ≤ M ∧ Module.finrank F H = k :=
  (chowdhury_patkos_combined hk hℋ hm hcard).2

end ChowdhuryPatkos

section SubspaceLovaszShadow

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- **Subspace Lovász Lower-Shadow Theorem**: in a finite-dimensional left vector space $V$ over a
finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$, for any $k \ge 1$, any
$k$-uniform family $\mathcal{H}$ of subspaces of $V$, and any real parameter $m \ge k$ satisfying
$\binom{m}{k}_q \le |\mathcal{H}|$, the lower shadow obeys
$\binom{m}{k - 1}_q \le |\partial_k(\mathcal{H})|$. -/
theorem realQBinom_le_card_subspaceShadow {k : ℕ} (hk : 1 ≤ k)
    {ℋ : Finset (Submodule F V)}
    (hℋ : ∀ ⦃H : Submodule F V⦄, H ∈ ℋ → Module.finrank F H = k)
    {m : ℝ} (hm : (k : ℝ) ≤ m)
    (hcard : realQBinom (Nat.card F) m k ≤ (#ℋ : ℝ)) :
    realQBinom (Nat.card F) m (k - 1) ≤ (#(subspaceShadow F V k ℋ) : ℝ) := by
  have hq1 : (1 : ℝ) < (Nat.card F : ℝ) := one_lt_natCard_real
  have hℋ_pos : 0 < #ℋ := by
    have h1 : (1 : ℝ) ≤ (#ℋ : ℝ) := by
      calc (1 : ℝ) = realQBinom (Nat.card F) (k : ℝ) k := (realQBinom_self hq1 k).symm
        _ ≤ realQBinom (Nat.card F) m k :=
            (realQBinom_le_iff_le hq1 hk
              (by exact_mod_cast Nat.sub_le k 1)
              ((by exact_mod_cast Nat.sub_le k 1 : ((k - 1 : ℕ) : ℝ) ≤ k).trans hm)).mpr hm
        _ ≤ (#ℋ : ℝ) := hcard
    exact_mod_cast (zero_lt_one.trans_le h1)
  obtain ⟨H₀, hH₀⟩ := Finset.card_pos.mp hℋ_pos
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [Nat.sub_self, realQBinom_zero_right]
    have hbot_mem : (⊥ : Submodule F V) ∈ subspaceShadow F V 1 ℋ :=
      mem_subspaceShadow_iff.mpr ⟨le_rfl, finrank_bot F V, H₀, hH₀, bot_le⟩
    have hpos : 1 ≤ #(subspaceShadow F V 1 ℋ) := Finset.card_pos.mpr ⟨⊥, hbot_mem⟩
    exact_mod_cast hpos
  · have hkm1 : 1 ≤ k - 1 := by omega
    let 𝒢 := subspaceShadow F V k ℋ
    have h𝒢_unif : ∀ ⦃G : Submodule F V⦄, G ∈ 𝒢 → Module.finrank F G = k - 1 :=
      fun _ hG ↦ (mem_subspaceShadow_iff.mp hG).2.1
    obtain ⟨G₀, hG₀H₀, hG₀dim⟩ :=
      exists_le_and_finrank_eq H₀ (h := k - 1) (by rw [hℋ hH₀]; omega)
    have h𝒢_ge_one : 1 ≤ #𝒢 :=
      Finset.card_pos.mpr ⟨G₀, mem_subspaceShadow_iff.mpr ⟨hk, hG₀dim, H₀, hH₀, hG₀H₀⟩⟩
    obtain ⟨x, hx_sub, hx_eq⟩ := exists_realQBinom_eq hq1 hkm1 (Nat.cast_nonneg #𝒢)
    have hsub_le : ((k - 1 - 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (k - 1) 1
    have hkm1_le_x : ((k - 1 : ℕ) : ℝ) ≤ x := by
      rw [← realQBinom_le_iff_le hq1 hkm1 hsub_le hx_sub, realQBinom_self hq1 (k - 1), hx_eq]
      exact_mod_cast h𝒢_ge_one
    have hadj_card : (#ℋ : ℝ) ≤ (#(subspaceCoShadow F V (k - 1) 𝒢) : ℝ) := by
      exact_mod_cast Finset.card_le_card (subset_subspaceCoShadow_subspaceShadow hk hℋ)
    have hcp := card_subspaceCoShadow_le_realQBinom hkm1 h𝒢_unif hkm1_le_x hx_eq.symm
    rw [Nat.sub_add_cancel hk] at hcp
    have hm_sub : ((k - 1 : ℕ) : ℝ) ≤ m :=
      (by exact_mod_cast Nat.sub_le k 1 : ((k - 1 : ℕ) : ℝ) ≤ k).trans hm
    have hm_le_x : m ≤ x :=
      (realQBinom_le_iff_le hq1 hk hm_sub hkm1_le_x).mp (hcard.trans (hadj_card.trans hcp))
    rw [← hx_eq]
    exact (realQBinom_le_iff_le hq1 hkm1 (hsub_le.trans hm_sub) hx_sub).mpr hm_le_x

/-- Equality-hypothesis specialization of `Submodule.realQBinom_le_card_subspaceShadow`: when
$k \ge 1$, $m \ge k$, and $|\mathcal{H}| = \binom{m}{k}_q$, one has
$\binom{m}{k - 1}_q \le |\partial_k(\mathcal{H})|$. -/
theorem realQBinom_le_card_subspaceShadow_of_card_eq {k : ℕ} (hk : 1 ≤ k)
    {ℋ : Finset (Submodule F V)}
    (hℋ : ∀ ⦃H : Submodule F V⦄, H ∈ ℋ → Module.finrank F H = k)
    {m : ℝ} (hm : (k : ℝ) ≤ m)
    (hcard : (#ℋ : ℝ) = realQBinom (Nat.card F) m k) :
    realQBinom (Nat.card F) m (k - 1) ≤ (#(subspaceShadow F V k ℋ) : ℝ) :=
  realQBinom_le_card_subspaceShadow hk hℋ hm hcard.symm.le

/-- **Subspace Lovász Lower-Shadow Equality Characterization**: in a finite-dimensional left vector
space $V$ over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$, for
$k \ge 2$, a $k$-uniform family $\mathcal{H}$ of subspaces of $V$, and a real parameter $m \ge k$
with $|\mathcal{H}| = \binom{m}{k}_q$, equality $|\partial_k(\mathcal{H})| = \binom{m}{k - 1}_q$
holds if and only if $m = m_0$ for some natural number $m_0 \ge k$ and $\mathcal{H}$ consists of all
$k$-dimensional subspaces contained in an $m_0$-dimensional subspace $M \le V$. -/
theorem card_subspaceShadow_eq_realQBinom_iff {k : ℕ} (hk : 2 ≤ k)
    {ℋ : Finset (Submodule F V)}
    (hℋ : ∀ ⦃H : Submodule F V⦄, H ∈ ℋ → Module.finrank F H = k)
    {m : ℝ} (hm : (k : ℝ) ≤ m) (hcard : (#ℋ : ℝ) = realQBinom (Nat.card F) m k) :
    (#(subspaceShadow F V k ℋ) : ℝ) = realQBinom (Nat.card F) m (k - 1) ↔
      ∃ (M : Submodule F V) (m₀ : ℕ),
        k ≤ m₀ ∧ (m₀ : ℝ) = m ∧ Module.finrank F M = m₀ ∧
          ∀ H : Submodule F V, H ∈ ℋ ↔ H ≤ M ∧ Module.finrank F H = k := by
  have hk1 : 1 ≤ k := by omega
  have hkm1 : 1 ≤ k - 1 := by omega
  refine ⟨fun hshad_eq ↦ ?_, ?_⟩
  · let 𝒢 := subspaceShadow F V k ℋ
    have h𝒢_unif : ∀ ⦃G : Submodule F V⦄, G ∈ 𝒢 → Module.finrank F G = k - 1 :=
      fun _ hG ↦ (mem_subspaceShadow_iff.mp hG).2.1
    have hm_km1 : ((k - 1 : ℕ) : ℝ) ≤ m :=
      (by exact_mod_cast Nat.sub_le k 1 : ((k - 1 : ℕ) : ℝ) ≤ k).trans hm
    have hadj_sub : ℋ ⊆ subspaceCoShadow F V (k - 1) 𝒢 :=
      subset_subspaceCoShadow_subspaceShadow hk1 hℋ
    have hadj_le : (#ℋ : ℝ) ≤ (#(subspaceCoShadow F V (k - 1) 𝒢) : ℝ) := by
      exact_mod_cast Finset.card_le_card hadj_sub
    have hcp_le := card_subspaceCoShadow_le_realQBinom hkm1 h𝒢_unif hm_km1 hshad_eq
    rw [Nat.sub_add_cancel hk1] at hcp_le
    have hco_eq : (#(subspaceCoShadow F V (k - 1) 𝒢) : ℝ) = realQBinom (Nat.card F) m k :=
      le_antisymm hcp_le (hcard ▸ hadj_le)
    have hℋ_eq_co : ℋ = subspaceCoShadow F V (k - 1) 𝒢 := by
      refine Finset.eq_of_subset_of_card_le hadj_sub ?_
      have hcast_eq : (#(subspaceCoShadow F V (k - 1) 𝒢) : ℝ) = (#ℋ : ℝ) :=
        hco_eq.trans hcard.symm
      exact (Nat.cast_inj.mp hcast_eq).le
    have hco_eq' : (#(subspaceCoShadow F V (k - 1) 𝒢) : ℝ) =
        realQBinom (Nat.card F) m (k - 1 + 1) := by
      rwa [Nat.sub_add_cancel hk1]
    obtain ⟨M, m₀, -, hm₀_real, hMdim, h𝒢_iff⟩ :=
      (card_subspaceCoShadow_eq_realQBinom_iff hkm1 h𝒢_unif hm_km1 hshad_eq).mp hco_eq'
    have hkm₀ : k ≤ m₀ := by
      have hle : (k : ℝ) ≤ (m₀ : ℝ) := hm₀_real.symm ▸ hm
      exact Nat.cast_le.mp hle
    refine ⟨M, m₀, hkm₀, hm₀_real, hMdim, fun H ↦ ?_⟩
    rw [hℋ_eq_co, mem_subspaceCoShadow_iff_of_forall_mem_iff hkm1 h𝒢_iff, Nat.sub_add_cancel hk1]
  · rintro ⟨M, m₀, hkm₀, rfl, hMdim, hM_iff⟩
    rw [card_subspaceShadow_of_eq_le hk1 hkm₀ hMdim hM_iff,
      realQBinom_natCast_both two_le_natCard]

end SubspaceLovaszShadow

section ChowdhuryPatkosWitnesses

/-- Concrete attainment and non-tautology witness on $\mathbb{F}_2^4$ (`k = 2`, `m = 3`): the
$7$-element family $\mathcal{H} = \mathcal{G}_2(M)$ of planes inside a $3$-dimensional hyperplane
$M \le \mathbb{F}_2^4$ attains both the Chowdhury–Patkós upper bound
$|\chi_2(\mathcal{H})| = 1 = \binom{3}{3}_2$ and the subspace Lovász lower-shadow bound
$|\partial_2(\mathcal{H})| = 7 = \binom{3}{1}_2$, while $\mathbb{F}_2^4$ also contains a
$3$-dimensional subspace outside $\chi_2(\mathcal{H})$ and a $1$-dimensional line outside
$\partial_2(\mathcal{H})$. -/
theorem exists_subspaceShadow_attainment_zmod_two_fin_four :
    ∃ (ℋ : Finset (Submodule (ZMod 2) (Fin 4 → ZMod 2)))
      (T_out L_out : Submodule (ZMod 2) (Fin 4 → ZMod 2)),
      (∀ ⦃H⦄, H ∈ ℋ → Module.finrank (ZMod 2) H = 2) ∧
      #ℋ = 7 ∧
      #(subspaceCoShadow (ZMod 2) (Fin 4 → ZMod 2) 2 ℋ) = 1 ∧
      #(subspaceShadow (ZMod 2) (Fin 4 → ZMod 2) 2 ℋ) = 7 ∧
      Module.finrank (ZMod 2) T_out = 3 ∧
      T_out ∉ subspaceCoShadow (ZMod 2) (Fin 4 → ZMod 2) 2 ℋ ∧
      Module.finrank (ZMod 2) L_out = 1 ∧
      L_out ∉ subspaceShadow (ZMod 2) (Fin 4 → ZMod 2) 2 ℋ := by
  classical
  let V₄ := Fin 4 → ZMod 2
  have hdimV : Module.finrank (ZMod 2) V₄ = 4 := Module.finrank_fin_fun (ZMod 2)
  have hcardF : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  obtain ⟨M, -, hMdim⟩ :=
    exists_le_and_finrank_eq (F := ZMod 2) (V := V₄) ⊤
      (h := 3) (by rw [finrank_top, hdimV]; decide)
  let ℋ : Finset (Submodule (ZMod 2) V₄) :=
    Finset.univ.filter (fun H : Submodule (ZMod 2) V₄ ↦ H ≤ M ∧ Module.finrank (ZMod 2) H = 2)
  have hM_iff : ∀ H : Submodule (ZMod 2) V₄, H ∈ ℋ ↔ H ≤ M ∧ Module.finrank (ZMod 2) H = 2 := by
    intro H
    simp [ℋ]
  have hcardℋ : #ℋ = 7 := by
    rw [card_le_and_finrank_eq M 2, hMdim, ← Nat.card_eq_fintype_card, hcardF]
    exact (qBinom_symm (2 : ℕ) (by decide : 1 ≤ 3)).trans qBinom_two_three_one
  have hco_card : #(subspaceCoShadow (ZMod 2) V₄ 2 ℋ) = 1 := by
    rw [card_subspaceCoShadow_of_eq_le (by decide) hMdim hM_iff, hcardF]
    exact qBinom_self 2 3
  have hshad_card : #(subspaceShadow (ZMod 2) V₄ 2 ℋ) = 7 := by
    rw [card_subspaceShadow_of_eq_le (by decide) (by decide) hMdim hM_iff, hcardF]
    exact qBinom_two_three_one
  have hnot_top : ¬ (⊤ : Submodule (ZMod 2) V₄) ≤ M := fun htop ↦ by
    have hle := finrank_mono htop
    rw [finrank_top, hdimV, hMdim] at hle
    omega
  obtain ⟨v, -, hvM⟩ := not_le_iff_exists_mem_notMem.mp hnot_top
  have hv0 : v ≠ 0 := fun h0 ↦ hvM (h0 ▸ M.zero_mem)
  let L_out : Submodule (ZMod 2) V₄ := (ZMod 2) ∙ v
  have hL_dim : Module.finrank (ZMod 2) L_out = 1 := finrank_span_singleton hv0
  have hL_not_shad : L_out ∉ subspaceShadow (ZMod 2) V₄ 2 ℋ := by
    rw [mem_subspaceShadow_iff]
    rintro ⟨-, -, H, hH, hLH⟩
    exact hvM (((hM_iff H).mp hH).1 (hLH (mem_span_singleton_self v)))
  obtain ⟨T_out, hLT_out, -, hT_dim⟩ :=
    exists_le_and_le_and_finrank_eq_of_le (le_top : L_out ≤ ⊤) (h := 3)
      (by rw [hL_dim]; decide) (by rw [finrank_top, hdimV]; decide)
  have hT_not_co : T_out ∉ subspaceCoShadow (ZMod 2) V₄ 2 ℋ := by
    rw [mem_subspaceCoShadow_iff_of_forall_mem_iff (by decide) hM_iff]
    rintro ⟨hTM, -⟩
    exact hvM (hTM (hLT_out (mem_span_singleton_self v)))
  exact ⟨ℋ, T_out, L_out, fun _ hH ↦ ((hM_iff _).mp hH).2, hcardℋ, hco_card, hshad_card,
    hT_dim, hT_not_co, hL_dim, hL_not_shad⟩

/-- Strict non-attainment witness on $\mathbb{F}_2^4$ (`k = 1`, `m = 2`): three non-coplanar
coordinate lines in $\mathbb{F}_2^4$ form a $1$-uniform family $\mathcal{H}$ of cardinality
$3 = \binom{2}{1}_2$ whose co-shadow $\chi_1(\mathcal{H})$ is empty ($0 < 1 = \binom{2}{2}_2$). -/
theorem exists_subspaceCoShadow_strict_lt_zmod_two_fin_four :
    ∃ ℋ : Finset (Submodule (ZMod 2) (Fin 4 → ZMod 2)),
      (∀ ⦃H⦄, H ∈ ℋ → Module.finrank (ZMod 2) H = 1) ∧
      (#ℋ : ℝ) = realQBinom (Nat.card (ZMod 2)) 2 1 ∧
      subspaceCoShadow (ZMod 2) (Fin 4 → ZMod 2) 1 ℋ = ∅ ∧
      (#(subspaceCoShadow (ZMod 2) (Fin 4 → ZMod 2) 1 ℋ) : ℝ) <
        realQBinom (Nat.card (ZMod 2)) 2 2 := by
  classical
  let e : Fin 4 → (Fin 4 → ZMod 2) := fun i ↦ Pi.single i 1
  have he_ne (i : Fin 4) : e i ≠ 0 := fun h ↦ by
    have h1 : e i i = (0 : Fin 4 → ZMod 2) i := congrFun h i
    simp [e] at h1
  let L₀ : Submodule (ZMod 2) (Fin 4 → ZMod 2) := (ZMod 2) ∙ e 0
  let L₁ : Submodule (ZMod 2) (Fin 4 → ZMod 2) := (ZMod 2) ∙ e 1
  let L₂ : Submodule (ZMod 2) (Fin 4 → ZMod 2) := (ZMod 2) ∙ e 2
  have hnot_mem {i j : Fin 4} (hij : i ≠ j) : e i ∉ ((ZMod 2) ∙ e j) := by
    rw [mem_span_singleton]
    rintro ⟨c, hc⟩
    have hval : (c • e j) i = e i i := congrFun hc i
    simp [e, hij.symm] at hval
  have he2_not_sup : e 2 ∉ L₀ ⊔ L₁ := by
    rw [mem_sup]
    rintro ⟨u, hu, v, hv, huv⟩
    rw [mem_span_singleton] at hu hv
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    have hval : (a • e 0 + b • e 1) 2 = e 2 2 := congrFun huv 2
    simp [e] at hval
  have hne01 : L₀ ≠ L₁ := fun heq ↦ by
    have hmem : e 0 ∈ L₀ := mem_span_singleton_self (e 0)
    rw [heq] at hmem
    exact hnot_mem (by decide : (0 : Fin 4) ≠ 1) hmem
  have hne02 : L₀ ≠ L₂ := fun heq ↦ by
    have hmem : e 0 ∈ L₀ := mem_span_singleton_self (e 0)
    rw [heq] at hmem
    exact hnot_mem (by decide : (0 : Fin 4) ≠ 2) hmem
  have hne12 : L₁ ≠ L₂ := fun heq ↦ by
    have hmem : e 1 ∈ L₁ := mem_span_singleton_self (e 1)
    rw [heq] at hmem
    exact hnot_mem (by decide : (1 : Fin 4) ≠ 2) hmem
  let ℋ : Finset (Submodule (ZMod 2) (Fin 4 → ZMod 2)) := {L₀, L₁, L₂}
  have hℋ_unif : ∀ ⦃H⦄, H ∈ ℋ → Module.finrank (ZMod 2) H = 1 := by
    intro H hH
    simp only [ℋ, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl | rfl
    · exact finrank_span_singleton (he_ne 0)
    · exact finrank_span_singleton (he_ne 1)
    · exact finrank_span_singleton (he_ne 2)
  have hcard3 : #ℋ = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne12]
    · simp [hne01, hne02]
  have hcard_real : (#ℋ : ℝ) = realQBinom (Nat.card (ZMod 2)) 2 1 := by
    rw [hcard3, Nat.card_zmod, Nat.cast_ofNat, realQBinom_one_right]
    norm_num
  have hrhs1 : realQBinom (Nat.card (ZMod 2)) 2 2 = 1 := by
    rw [Nat.card_zmod]
    exact realQBinom_self (by norm_num) 2
  have hnot_eq : (#(subspaceCoShadow (ZMod 2) (Fin 4 → ZMod 2) 1 ℋ) : ℝ) ≠
      realQBinom (Nat.card (ZMod 2)) 2 2 := by
    intro heq_co
    have heq_co' : (#(subspaceCoShadow (ZMod 2) (Fin 4 → ZMod 2) 1 ℋ) : ℝ) =
        realQBinom (Nat.card (ZMod 2)) 2 (1 + 1) := heq_co
    obtain ⟨M, m₀, -, hm₀2, hMdim, hM_iff⟩ :=
      (card_subspaceCoShadow_eq_realQBinom_iff le_rfl hℋ_unif (by norm_num) hcard_real).mp heq_co'
    have hm₀_eq : m₀ = 2 := by exact_mod_cast hm₀2
    have hL₀M : L₀ ≤ M := ((hM_iff L₀).mp (by simp [ℋ])).1
    have hL₁M : L₁ ≤ M := ((hM_iff L₁).mp (by simp [ℋ])).1
    have hL₂M : L₂ ≤ M := ((hM_iff L₂).mp (by simp [ℋ])).1
    have hdim01 : Module.finrank (ZMod 2) ↥(L₀ ⊔ L₁) = 2 := by
      rw [finrank_sup_span_singleton (hnot_mem (by decide : (1 : Fin 4) ≠ 0)),
        finrank_span_singleton (he_ne 0)]
    have hdim012 : Module.finrank (ZMod 2) ↥(L₀ ⊔ L₁ ⊔ L₂) = 3 := by
      rw [finrank_sup_span_singleton he2_not_sup, hdim01]
    have hle : Module.finrank (ZMod 2) ↥(L₀ ⊔ L₁ ⊔ L₂) ≤ Module.finrank (ZMod 2) M :=
      finrank_mono (sup_le (sup_le hL₀M hL₁M) hL₂M)
    omega
  have hub := card_subspaceCoShadow_le_realQBinom le_rfl hℋ_unif (by norm_num) hcard_real
  have hlt : (#(subspaceCoShadow (ZMod 2) (Fin 4 → ZMod 2) 1 ℋ) : ℝ) <
      realQBinom (Nat.card (ZMod 2)) 2 2 := lt_of_le_of_ne hub hnot_eq
  have hemp : subspaceCoShadow (ZMod 2) (Fin 4 → ZMod 2) 1 ℋ = ∅ := by
    rw [← Finset.card_eq_zero]
    have hlt1 : (#(subspaceCoShadow (ZMod 2) (Fin 4 → ZMod 2) 1 ℋ) : ℝ) < 1 := hrhs1 ▸ hlt
    have hlt_nat : #(subspaceCoShadow (ZMod 2) (Fin 4 → ZMod 2) 1 ℋ) < 1 := by
      exact_mod_cast hlt1
    omega
  exact ⟨ℋ, hℋ_unif, hcard_real, hemp, hlt⟩

/-- Sharpness of the lower bound $m \ge k$ in `Submodule.realQBinom_le_card_subspaceShadow` on
$\mathbb{F}_2^4$ at $\mathcal{H} = \emptyset$, $k = 1$, and $m = 0 = k - 1$: even though
$|\emptyset| = 0 = \binom{0}{1}_2$, one has
$|\partial_1(\emptyset)| = 0 < 1 = \binom{0}{0}_2$. -/
theorem subspaceShadow_empty_lt_realQBinom_zmod_two_fin_four :
    let ℋ : Finset (Submodule (ZMod 2) (Fin 4 → ZMod 2)) := ∅
    (∀ ⦃H⦄, H ∈ ℋ → Module.finrank (ZMod 2) H = 1) ∧
      (#ℋ : ℝ) = realQBinom (Nat.card (ZMod 2)) 0 1 ∧
      (#(subspaceShadow (ZMod 2) (Fin 4 → ZMod 2) 1 ℋ) : ℝ) <
        realQBinom (Nat.card (ZMod 2)) 0 (1 - 1) := by
  dsimp only
  refine ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), ?_, ?_⟩
  · rw [Finset.card_empty, Nat.cast_zero, Nat.card_zmod, Nat.cast_ofNat]
    have h := realQBinom_self_sub_one (q := 2) (k := 1) (by norm_num) le_rfl
    simpa using h.symm
  · have hemp : subspaceShadow (ZMod 2) (Fin 4 → ZMod 2) 1 ∅ = ∅ := by
      ext G
      simp
    rw [hemp, Finset.card_empty, Nat.cast_zero, Nat.sub_self, realQBinom_zero_right]
    exact zero_lt_one

/-- Sharpness of $k \ge 2$ in `Submodule.card_subspaceShadow_eq_realQBinom_iff` on
$\mathbb{F}_2^4$: at $k = 1$, a $2$-element family $\mathcal{H}$ of lines has $|\mathcal{H}| = 2 =
\binom{m}{1}_2$ for a non-integer $m \in (1, 2)$ and attains
$|\partial_1(\mathcal{H})| = 1 = \binom{m}{0}_2$, yet admits no integer $m_0$ with $m_0 = m$. -/
theorem exists_card_subspaceShadow_eq_one_non_nat_zmod_two_fin_four :
    ∃ (ℋ : Finset (Submodule (ZMod 2) (Fin 4 → ZMod 2))) (m : ℝ),
      1 < m ∧ m < 2 ∧
      (∀ ⦃H⦄, H ∈ ℋ → Module.finrank (ZMod 2) H = 1) ∧
      (#ℋ : ℝ) = realQBinom (Nat.card (ZMod 2)) m 1 ∧
      (#(subspaceShadow (ZMod 2) (Fin 4 → ZMod 2) 1 ℋ) : ℝ) =
        realQBinom (Nat.card (ZMod 2)) m (1 - 1) ∧
      ¬ ∃ m₀ : ℕ, (m₀ : ℝ) = m := by
  classical
  let e : Fin 4 → (Fin 4 → ZMod 2) := fun i ↦ Pi.single i 1
  have he0 : e 0 ≠ 0 := fun h ↦ by
    have h1 : e 0 0 = (0 : Fin 4 → ZMod 2) 0 := congrFun h 0
    simp [e] at h1
  have he1 : e 1 ≠ 0 := fun h ↦ by
    have h1 : e 1 1 = (0 : Fin 4 → ZMod 2) 1 := congrFun h 1
    simp [e] at h1
  let L₀ : Submodule (ZMod 2) (Fin 4 → ZMod 2) := (ZMod 2) ∙ e 0
  let L₁ : Submodule (ZMod 2) (Fin 4 → ZMod 2) := (ZMod 2) ∙ e 1
  have hne : L₀ ≠ L₁ := fun heq ↦ by
    have hmem : e 0 ∈ L₀ := mem_span_singleton_self (e 0)
    rw [heq, mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hval : (c • e 1) 0 = e 0 0 := congrFun hc 0
    simp [e] at hval
  let ℋ : Finset (Submodule (ZMod 2) (Fin 4 → ZMod 2)) := {L₀, L₁}
  have hℋ_unif : ∀ ⦃H⦄, H ∈ ℋ → Module.finrank (ZMod 2) H = 1 := by
    intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hH1
    · exact finrank_span_singleton he0
    · rw [Finset.mem_singleton.mp hH1]
      exact finrank_span_singleton he1
  have hcard2 : #ℋ = 2 := Finset.card_pair hne
  obtain ⟨m, hm0, hm_eq⟩ := exists_realQBinom_eq (q := 2) (k := 1) (by norm_num) le_rfl
    (y := 2) (by norm_num)
  have hm_gt1 : 1 < m := by
    refine (realQBinom_lt_iff_lt (by norm_num : (1 : ℝ) < 2) (le_rfl : 1 ≤ 1)
      (by norm_num) hm0).mp ?_
    rw [hm_eq, realQBinom_one_right]
    norm_num
  have hm_lt2 : m < 2 := by
    refine (realQBinom_lt_iff_lt (by norm_num : (1 : ℝ) < 2) (le_rfl : 1 ≤ 1)
      hm0 (by norm_num)).mp ?_
    rw [hm_eq, realQBinom_one_right]
    norm_num
  have hshad_bot : subspaceShadow (ZMod 2) (Fin 4 → ZMod 2) 1 ℋ = {⊥} := by
    ext G
    simp only [mem_subspaceShadow_iff, le_rfl, true_and, Nat.sub_self, Finset.mem_singleton,
      finrank_eq_zero]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, L₀, by simp [ℋ], h ▸ bot_le⟩⟩
  refine ⟨ℋ, m, hm_gt1, hm_lt2, hℋ_unif, ?_, ?_, ?_⟩
  · rw [hcard2, Nat.card_zmod, Nat.cast_ofNat, hm_eq]
  · rw [hshad_bot, Finset.card_singleton, Nat.cast_one, Nat.sub_self, realQBinom_zero_right]
  · rintro ⟨m₀, rfl⟩
    have h1 : 1 < m₀ := by exact_mod_cast hm_gt1
    have h2 : m₀ < 2 := by exact_mod_cast hm_lt2
    omega

end ChowdhuryPatkosWitnesses

end Submodule
