module

public import PaperLib.LinearAlgebra.FiniteDimensional.Hsieh

/-!
# Middle-Dimension Rigidity and Full Equality Classification for Hsieh's $q$-Erdős–Ko–Rado Theorem

This module completes the equality classification of Hsieh's $q$-Erdős–Ko–Rado theorem at the
critical middle dimension $\dim_F V = 2k$ over any finite division ring $F$ ($q = |F|$), unifying
it with the strict-inequality regime $2k < \dim_F V$ from
`PaperLib.LinearAlgebra.FiniteDimensional.Hsieh` and contrasting it with the sub-middle regime
$\dim_F V = 2k - 1$:

- **Middle-dimension maximality, pencil rigidity, and local trace kernels**: for an extremal
  $k$-uniform intersecting family $\mathcal{F}$ of size $\binom{2k - 1}{k - 1}_q$ in a $2k$-space
  $V$ ($k \ge 1$), every excluded $k$-subspace $B \notin \mathcal{F}$ meets some $A' \in
  \mathcal{F}$ trivially (`Submodule.exists_disjoint_mem_of_notMem_middle`); consequently, any
  pencil $[W, U]_k$ ($\dim_F W = k - 1$, $\dim_F U = k + 1$) containing two distinct members of
  $\mathcal{F}$ lies wholly in $\mathcal{F}$ (`Submodule.mem_of_pencil_two_mem_middle`), and on
  every $(k + 1)$-subspace $U$ meeting $\mathcal{F}$, membership in $\mathcal{F}$ among
  $k$-subspaces of $U$ is governed by containing the local trace kernel
  $K_U = \bigsqcap \{A \in \mathcal{F} \mid A \le U\}$
  (`Submodule.mem_iff_sInf_le_of_finrank_succ_middle`).
- **Spectral line-weight trichotomy**: expanding $\mathbf{1}_{\mathcal{F}, k} = W_{1, k}^{\top} y$
  via `GrassmannScheme.sliceIndicator_mem_inclSubspace_one_of_card_eq`, the line weights satisfy
  $\sum_L y(L) = 1$, $\sum_{L \not\le A} y(L) = 0$ for $A \in \mathcal{F}$, the exact line-degree
  identity $|\{A \in \mathcal{F} \mid L_0 \le A\}| = q^{k - 1} \binom{2k - 2}{k - 1}_q y(L_0) +
  \binom{2k - 2}{k - 2}_q$, and—by injectivity of $W_{1, k}^{\top}$ on $U$—an explicit local
  formula determined by $r_U = \dim_F K_U \in \{0, \dots, k\}$
  (`GrassmannScheme.line_weight_eq_of_finrank_succ_middle`).
- **Middle-dimension and unified equality classifications**: if $r_U = 1$ occurs, $y(K_U) = 1$
  yields a star; otherwise the positive-weight lines span a $(2k - 1)$-dimensional hyperplane
  $Y \le V$ containing every $A \in \mathcal{F}$
  (`Submodule.isStar_or_exists_hyperplane_of_card_eq_middle`,
  `Submodule.card_eq_qBinom_middle_iff`, `Submodule.natCard_eq_qBinom_middle_iff`), yielding the
  unified $2k \le \dim_F V$ classification (`Submodule.card_eq_qBinom_pred_iff_of_two_mul_le`,
  `Submodule.natCard_eq_qBinom_pred_iff_of_two_mul_le`).
- **Sub-middle $\dim_F V = 2k - 1$ regime and `[Nontrivial]` witnesses**: when $\dim_F V < 2k$,
  every $k$-uniform family is intersecting (`Submodule.isIntersectingFamily_of_finrank_lt_two_mul`),
  with unique maximum $\binom{2k - 1}{k}_q$ attained only by the full $k$-Grassmannian when
  $\dim_F V = 2k - 1$ (`Submodule.card_le_qBinom_of_finrank_eq_two_mul_sub_one`,
  `Submodule.card_eq_qBinom_iff_of_finrank_eq_two_mul_sub_one`), certified on $\mathbb{F}_2^4$ and
  $\mathbb{F}_2^3$.

## Main declarations

- `Submodule.exists_disjoint_mem_of_notMem_middle`,
  `Submodule.eq_of_mem_pencil_of_notMem_middle`,
  `Submodule.mem_of_pencil_two_mem_middle`,
  `Submodule.mem_iff_sInf_le_of_finrank_succ_middle`: maximality, middle-dimension pencil lemma,
  and local trace-kernel characterization on $(k + 1)$-subspaces.
- `GrassmannScheme.sum_line_weight_eq_one_middle`,
  `GrassmannScheme.sum_line_weight_not_le_eq_zero_middle`,
  `GrassmannScheme.card_filter_line_le_eq_weight_middle`,
  `GrassmannScheme.line_weight_eq_of_finrank_succ_middle`: global and local spectral line-weight
  laws at $\dim_F V = 2k$.
- `Submodule.isStar_or_exists_hyperplane_of_card_eq_middle`,
  `Submodule.natCard_hyperplaneSubspaceSet`,
  `Submodule.card_eq_qBinom_middle_iff`,
  `Submodule.natCard_eq_qBinom_middle_iff`: middle-dimension star-or-hyperplane equality
  classifications in `Finset` and `Set` / `Nat.card` forms.
- `Submodule.card_eq_qBinom_pred_iff_of_two_mul_le`,
  `Submodule.natCard_eq_qBinom_pred_iff_of_two_mul_le`,
  `Submodule.isIntersectingFamily_of_finrank_lt_two_mul`,
  `Submodule.card_le_qBinom_of_finrank_eq_two_mul_sub_one`,
  `Submodule.card_eq_qBinom_iff_of_finrank_eq_two_mul_sub_one`,
  `Submodule.exists_middle_rigidity_witness_zmod_two_fin_four`,
  `Submodule.exists_two_mul_sub_one_witness_zmod_two_fin_three`: unified $2k \le \dim_F V$
  classification, sub-middle $\dim_F V = 2k - 1$ classification, and `[Nontrivial]` witnesses.

## References

* Yunjing Shan, Junling Zhou, *On cover-free families of finite vector spaces*, arXiv:2407.20614
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

/-! ### 1. Arithmetic monotonicity helpers and middle-dimension pencil rigidity -/

namespace Submodule

section QBinomMonoHelpers

private lemma qBinom_le_succ_left_nat (q n k : ℕ) : qBinom q n k ≤ qBinom q (n + 1) k := by
  cases k with
  | zero => simp
  | succ r =>
    rw [qBinom_succ_succ_dual]
    exact Nat.le_add_left _ _

private lemma qBinom_mono_left_nat (q : ℕ) {a b : ℕ} (hab : a ≤ b) (k : ℕ) :
    qBinom q a k ≤ qBinom q b k := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (qBinom_le_succ_left_nat q _ k)

private lemma qBinom_lt_of_lt_left_nat {q a b k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hkb : k ≤ b)
    (hab : a < b) : qBinom q a k < qBinom q b k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have hle : qBinom q a (r + 1) ≤ qBinom q m (r + 1) := qBinom_mono_left_nat q (by omega) (r + 1)
  have hpos : 0 < q ^ (m - r) * qBinom q m r :=
    Nat.mul_pos (Nat.pow_pos hq) (Nat.qBinom_pos q (by omega : r ≤ m))
  have hlt : qBinom q m (r + 1) < qBinom q (m + 1) (r + 1) := by
    rw [qBinom_succ_succ_dual]
    omega
  exact hle.trans_lt hlt

end QBinomMonoHelpers

section PencilRigidity

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- **Middle-Dimension Maximality**: if $\dim_F V = 2k$ ($k \ge 1$) and a $k$-uniform intersecting
family $\mathcal{F}$ attains $|\mathcal{F}| = \binom{2k - 1}{k - 1}_q$, then every $k$-dimensional
subspace $B \notin \mathcal{F}$ has trivial intersection $A' \sqcap B = \bot$ with at least one
member $A' \in \mathcal{F}$. -/
theorem exists_disjoint_mem_of_notMem_middle {k : ℕ} (hk : 1 ≤ k)
    (hdim : Module.finrank F V = 2 * k) {ℱ : Finset (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hint : IsIntersectingFamily (ℱ : Set (Submodule F V)))
    (hcard : #ℱ = qBinom (Fintype.card F) (2 * k - 1) (k - 1))
    {B : Submodule F V} (hBk : Module.finrank F B = k) (hBnot : B ∉ ℱ) :
    ∃ A' ∈ ℱ, A' ⊓ B = ⊥ := by
  classical
  by_contra! hall
  let ℱ' : Finset (Submodule F V) := insert B ℱ
  have hsz' : ∀ ⦃X⦄, X ∈ ℱ' → Module.finrank F X = k := by
    intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hXm
    · exact hBk
    · exact hsz hXm
  have hint' : IsIntersectingFamily (ℱ' : Set (Submodule F V)) := by
    rw [isIntersectingFamily_iff]
    intro X hX Y hY
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hX) with rfl | hXm <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hY) with rfl | hYm
    · rw [inf_idem]
      intro hbot
      rw [hbot, finrank_bot] at hBk
      omega
    · rw [inf_comm]
      exact hall Y hYm
    · exact hall X hXm
    · exact isIntersectingFamily_iff.mp hint hXm hYm
  have hle := GrassmannScheme.card_le_qBinom_pred_of_isIntersectingFamily hk (by omega) hsz' hint'
  rw [Finset.card_insert_of_notMem hBnot, hdim, ← hcard] at hle
  omega

/-- **Middle-Dimension Pencil Uniqueness**: in a $2k$-dimensional space $V$ ($k \ge 1$) with an
extremal $k$-uniform intersecting family $\mathcal{F}$ of size $\binom{2k - 1}{k - 1}_q$, if a
pencil $[W, U]_k$ ($\dim_F W = k - 1$, $\dim_F U = k + 1$) contains both a member $A \in
\mathcal{F}$ and a non-member $B \notin \mathcal{F}$, then $A$ is the unique member of $\mathcal{F}$
in $[W, U]_k$. -/
theorem eq_of_mem_pencil_of_notMem_middle {k : ℕ} (hk : 1 ≤ k)
    (hdim : Module.finrank F V = 2 * k) {ℱ : Finset (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hint : IsIntersectingFamily (ℱ : Set (Submodule F V)))
    (hcard : #ℱ = qBinom (Fintype.card F) (2 * k - 1) (k - 1))
    {W U A B C : Submodule F V} (hW : Module.finrank F W = k - 1)
    (hU : Module.finrank F U = k + 1) (hWA : W ≤ A) (hAU : A ≤ U) (hAmem : A ∈ ℱ)
    (hWB : W ≤ B) (hBU : B ≤ U) (hBk : Module.finrank F B = k) (hBnot : B ∉ ℱ)
    (hWC : W ≤ C) (hCU : C ≤ U) (hCmem : C ∈ ℱ) :
    C = A := by
  obtain ⟨A', hA'mem, hA'B⟩ :=
    exists_disjoint_mem_of_notMem_middle hk hdim hsz hint hcard hBk hBnot
  have hA'k : Module.finrank F A' = k := hsz hA'mem
  have hsup_top : A' ⊔ B = ⊤ := by
    have hmod := finrank_sup_add_finrank_inf_eq A' B
    rw [hA'B, finrank_bot, add_zero, hA'k, hBk] at hmod
    exact eq_top_of_finrank_eq (by omega)
  have hA'U_top : A' ⊔ U = ⊤ := top_unique (hsup_top ▸ sup_le_sup_left hBU A')
  let L₀ : Submodule F V := A' ⊓ U
  have hL₀_dim : Module.finrank F L₀ = 1 := by
    have hmod := finrank_sup_add_finrank_inf_eq A' U
    rw [hA'U_top, finrank_top, hdim, hA'k, hU] at hmod
    change _ + Module.finrank F L₀ = _ at hmod
    omega
  have hWL₀_bot : W ⊓ L₀ = ⊥ := by
    rw [eq_bot_iff]
    calc W ⊓ L₀ ≤ B ⊓ (A' ⊓ U) := inf_le_inf hWB le_rfl
      _ = A' ⊓ (B ⊓ U) := by ac_rfl
      _ = A' ⊓ B := by rw [inf_eq_left.mpr hBU]
      _ = ⊥ := hA'B
  have hjoin_eq : ∀ {X : Submodule F V}, W ≤ X → X ≤ U → X ∈ ℱ → W ⊔ L₀ = X := by
    intro X hWX hXU hXmem
    have hL₀X_ne : L₀ ⊓ X ≠ ⊥ := by
      have heq : L₀ ⊓ X = A' ⊓ X := by
        change (A' ⊓ U) ⊓ X = A' ⊓ X
        rw [inf_assoc, inf_eq_right.mpr hXU]
      rw [heq]
      exact isIntersectingFamily_iff.mp hint hA'mem hXmem
    have hL₀_le_X : L₀ ≤ X := by
      by_contra hnot
      have hlt : L₀ ⊓ X < L₀ := lt_of_le_of_ne inf_le_left fun heq ↦ hnot (heq ▸ inf_le_right)
      have hlt_dim := finrank_lt_finrank_of_lt hlt
      rw [hL₀_dim] at hlt_dim
      exact hL₀X_ne (finrank_eq_zero.mp (by omega))
    refine eq_of_le_of_finrank_eq (sup_le hWX hL₀_le_X) ?_
    have hmod := finrank_sup_add_finrank_inf_eq W L₀
    rw [hWL₀_bot, finrank_bot, add_zero, hW, hL₀_dim] at hmod
    rw [hsz hXmem]
    omega
  exact (hjoin_eq hWC hCU hCmem).symm.trans (hjoin_eq hWA hAU hAmem)

/-- **Middle-Dimension Pencil Two-Member Closure**: if $\dim_F V = 2k$ ($k \ge 1$), $\mathcal{F}$ is
an extremal $k$-uniform intersecting family of size $\binom{2k - 1}{k - 1}_q$, and a pencil
$[W, U]_k$ ($\dim_F W = k - 1$, $\dim_F U = k + 1$) contains two distinct members $A_1 \ne A_2$ of
$\mathcal{F}$, then every $k$-dimensional subspace $C$ with $W \le C \le U$ belongs to
$\mathcal{F}$. -/
theorem mem_of_pencil_two_mem_middle {k : ℕ} (hk : 1 ≤ k)
    (hdim : Module.finrank F V = 2 * k) {ℱ : Finset (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hint : IsIntersectingFamily (ℱ : Set (Submodule F V)))
    (hcard : #ℱ = qBinom (Fintype.card F) (2 * k - 1) (k - 1))
    {W U A₁ A₂ C : Submodule F V} (hW : Module.finrank F W = k - 1)
    (hU : Module.finrank F U = k + 1) (hWA₁ : W ≤ A₁) (hA₁U : A₁ ≤ U) (hA₁mem : A₁ ∈ ℱ)
    (hWA₂ : W ≤ A₂) (hA₂U : A₂ ≤ U) (hA₂mem : A₂ ∈ ℱ) (hne : A₁ ≠ A₂)
    (hWC : W ≤ C) (hCU : C ≤ U) (hCk : Module.finrank F C = k) :
    C ∈ ℱ := by
  by_contra hCnot
  exact hne (eq_of_mem_pencil_of_notMem_middle hk hdim hsz hint hcard hW hU
    hWA₂ hA₂U hA₂mem hWC hCU hCk hCnot hWA₁ hA₁U hA₁mem)

/-- **Local Trace-Kernel Characterization on $(k + 1)$-Subspaces**: if $\dim_F V = 2k$ ($k \ge 1$),
$\mathcal{F}$ is an extremal $k$-uniform intersecting family of size $\binom{2k - 1}{k - 1}_q$, and
$U \le V$ has $\dim_F U = k + 1$ and contains at least one member of $\mathcal{F}$, then for the
local intersection $K_U = \bigsqcap \{A \in \mathcal{F} \mid A \le U\} \le U$ and every
$k$-dimensional subspace $C \le U$, one has $C \in \mathcal{F} \iff K_U \le C$. -/
theorem mem_iff_sInf_le_of_finrank_succ_middle {k : ℕ} (hk : 1 ≤ k)
    (hdim : Module.finrank F V = 2 * k) {ℱ : Finset (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hint : IsIntersectingFamily (ℱ : Set (Submodule F V)))
    (hcard : #ℱ = qBinom (Fintype.card F) (2 * k - 1) (k - 1))
    {U : Submodule F V} (hU : Module.finrank F U = k + 1)
    (hneU : ∃ A ∈ ℱ, A ≤ U)
    {C : Submodule F V} (hCU : C ≤ U) (hCk : Module.finrank F C = k) :
    C ∈ ℱ ↔ sInf {A : Submodule F V | A ∈ ℱ ∧ A ≤ U} ≤ C := by
  classical
  set 𝒜 := ℱ.filter (fun A ↦ A ≤ U)
  have h𝒜_ne : 𝒜.Nonempty := by
    obtain ⟨A₀, hA₀, hA₀U⟩ := hneU
    exact ⟨A₀, Finset.mem_filter.mpr ⟨hA₀, hA₀U⟩⟩
  have hinf_eq : (𝒜.inf (id : Submodule F V → Submodule F V)) =
      sInf {A : Submodule F V | A ∈ ℱ ∧ A ≤ U} := by
    apply le_antisymm
    · exact le_sInf fun A hA ↦ Finset.inf_le (Finset.mem_filter.mpr hA)
    · exact Finset.le_inf fun A hA ↦ sInf_le (Finset.mem_filter.mp hA)
  rw [← hinf_eq]
  refine ⟨fun hCmem ↦ Finset.inf_le (Finset.mem_filter.mpr ⟨hCmem, hCU⟩), ?_⟩
  suffices hclosed : ∀ (𝒮 : Finset (Submodule F V)), 𝒮.Nonempty → 𝒮 ⊆ 𝒜 →
      ∀ D : Submodule F V, D ≤ U → Module.finrank F D = k →
        𝒮.inf (id : Submodule F V → Submodule F V) ≤ D → D ∈ ℱ from
    hclosed 𝒜 h𝒜_ne Finset.Subset.rfl C hCU hCk
  intro 𝒮 h𝒮ne
  induction h𝒮ne using Finset.Nonempty.cons_induction with
  | singleton A₁ =>
    intro hsub D _ hDk hle
    simp only [Finset.inf_singleton, id_eq] at hle
    have hA₁mem : A₁ ∈ ℱ := (Finset.mem_filter.mp (hsub (Finset.mem_singleton_self A₁))).1
    exact eq_of_le_of_finrank_eq hle ((hsz hA₁mem).trans hDk.symm) ▸ hA₁mem
  | cons A₁ 𝒮 hnotMem h𝒮ne ih =>
    intro hsub D hDU hDk hle
    have hA₁𝒜 : A₁ ∈ 𝒜 := hsub (Finset.mem_cons_self A₁ 𝒮)
    have hA₁mem : A₁ ∈ ℱ := (Finset.mem_filter.mp hA₁𝒜).1
    have hA₁U : A₁ ≤ U := (Finset.mem_filter.mp hA₁𝒜).2
    have hA₁k : Module.finrank F A₁ = k := hsz hA₁mem
    have h𝒮sub : 𝒮 ⊆ 𝒜 := (Finset.subset_cons hnotMem).trans hsub
    set I : Submodule F V := 𝒮.inf id
    have hIU : I ≤ U := by
      obtain ⟨A₀, hA₀⟩ := h𝒮ne
      exact (Finset.inf_le hA₀).trans (Finset.mem_filter.mp (h𝒮sub hA₀)).2
    rw [Finset.inf_cons, id_eq] at hle
    by_cases hIA₁ : I ≤ A₁
    · rw [inf_eq_right.mpr hIA₁] at hle
      exact ih h𝒮sub D hDU hDk hle
    · by_cases hDA₁ : D = A₁
      · exact hDA₁ ▸ hA₁mem
      · by_cases hID : I ≤ D
        · exact ih h𝒮sub D hDU hDk hID
        · have hdim_sup_A₁I : Module.finrank F ↥(A₁ ⊔ I) = k + 1 := by
            have hlt : A₁ < A₁ ⊔ I :=
              lt_of_le_of_ne le_sup_left fun heq ↦ hIA₁ (heq ▸ le_sup_right)
            have hlt_dim := finrank_lt_finrank_of_lt hlt
            have hle_dim := finrank_mono (sup_le hA₁U hIU)
            rw [hA₁k] at hlt_dim
            rw [hU] at hle_dim
            omega
          have hdim_I' : Module.finrank F ↥(A₁ ⊓ I) + 1 = Module.finrank F I := by
            have hmod := finrank_sup_add_finrank_inf_eq A₁ I
            rw [hdim_sup_A₁I, hA₁k] at hmod
            omega
          let W : Submodule F V := D ⊓ A₁
          have hW_dim : Module.finrank F W = k - 1 := by
            have hlt : D < D ⊔ A₁ := lt_of_le_of_ne le_sup_left fun heq ↦
              hDA₁ (eq_of_le_of_finrank_eq (heq ▸ le_sup_right) (hA₁k.trans hDk.symm)).symm
            have hlt_dim := finrank_lt_finrank_of_lt hlt
            have hle_dim := finrank_mono (sup_le hDU hA₁U)
            have hmod := finrank_sup_add_finrank_inf_eq D A₁
            rw [hDk] at hlt_dim
            rw [hU] at hle_dim
            rw [hDk, hA₁k] at hmod
            change Module.finrank F ↥(D ⊔ A₁) + Module.finrank F W = k + k at hmod
            omega
          have hWI_eq : W ⊓ I = A₁ ⊓ I := le_antisymm
            (inf_le_inf_right I inf_le_right) (le_inf (le_inf hle inf_le_left) inf_le_right)
          let E : Submodule F V := W ⊔ I
          have hEU : E ≤ U := sup_le (inf_le_left.trans hDU) hIU
          have hEk : Module.finrank F E = k := by
            have hmod := finrank_sup_add_finrank_inf_eq W I
            rw [hWI_eq, hW_dim, ← hdim_I'] at hmod
            change Module.finrank F E + _ = _ at hmod
            omega
          have hEmem : E ∈ ℱ := ih h𝒮sub E hEU hEk le_sup_right
          have hE_ne_A₁ : E ≠ A₁ := fun heq ↦ hIA₁ (heq ▸ le_sup_right)
          exact mem_of_pencil_two_mem_middle hk hdim hsz hint hcard hW_dim hU
            le_sup_left hEU hEmem inf_le_right hA₁U hA₁mem hE_ne_A₁ inf_le_left hDU hDk

end PencilRigidity

end Submodule

/-! ### 2. Spectral line-weight identities and exact local weight trichotomy -/

namespace GrassmannScheme

section MiddleWeights

private lemma natCast_qBinom_real (q n r : ℕ) :
    ((qBinom q n r : ℕ) : ℝ) = qBinom (q : ℝ) n r :=
  RingHom.map_qBinom (Nat.castRingHom ℝ) q n r

private lemma pos_qBinom_natCast (q : ℕ) {n r : ℕ} (hr : r ≤ n) :
    (0 : ℝ) < qBinom (q : ℝ) n r := by
  rw [← natCast_qBinom_real]
  exact Nat.cast_pos.mpr (Nat.qBinom_pos q hr)

private def liftSubSlice {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (U : Submodule F V) (j : ℕ) (M : Grassmannian F j U) : Grassmannian F j V :=
  M.map U.subtype U.injective_subtype

private lemma liftSubSlice_submodule {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (U : Submodule F V) (j : ℕ) (M : Grassmannian F j U) :
    (liftSubSlice U j M).submodule = M.submodule.map U.subtype :=
  rfl

private lemma liftSubSlice_injective {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (U : Submodule F V) (j : ℕ) : Function.Injective (liftSubSlice U j) :=
  Grassmannian.map_injective U.subtype U.injective_subtype

private lemma sum_filter_liftSubSlice {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [Fintype V] (U : Submodule F V) [Fintype U] {k : ℕ} (B' : Grassmannian F k U)
    (w : Grassmannian F 1 V → ℝ)
    [DecidablePred fun M : Grassmannian F 1 U ↦ M.submodule ≤ B'.submodule]
    [DecidablePred fun N : Grassmannian F 1 V ↦ N.submodule ≤ (liftSubSlice U k B').submodule] :
    (∑ M ∈ Finset.univ.filter (fun M : Grassmannian F 1 U ↦ M.submodule ≤ B'.submodule),
        w (liftSubSlice U 1 M)) =
      ∑ N ∈ Finset.univ.filter
          (fun N : Grassmannian F 1 V ↦ N.submodule ≤ (liftSubSlice U k B').submodule), w N := by
  refine Finset.sum_bij (fun M _ ↦ liftSubSlice U 1 M) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro M hM
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Submodule.map_mono (Finset.mem_filter.mp hM).2⟩
  · intro M₁ _ M₂ _ hEq
    exact liftSubSlice_injective U 1 hEq
  · intro N hN
    have hNB : N.submodule ≤ B'.submodule.map U.subtype := (Finset.mem_filter.mp hN).2
    have hNC : N.submodule ≤ U := hNB.trans (Submodule.map_subtype_le U B'.submodule)
    let M : Grassmannian F 1 U :=
      ⟨N.submodule.comap U.subtype, ⟨Module.Finite.of_finite,
        (Submodule.comapSubtypeEquivOfLe hNC).finrank_eq.trans N.finrank_submodule⟩⟩
    have hmapM : M.submodule.map U.subtype = N.submodule := by
      change (N.submodule.comap U.subtype).map U.subtype = N.submodule
      rw [Submodule.map_comap_eq, U.range_subtype, inf_eq_right.mpr hNC]
    have hMB' : M.submodule ≤ B'.submodule := fun x hx ↦ by
      have hxN : (x : V) ∈ N.submodule := hx
      rcases Submodule.mem_map.mp (hNB hxN) with ⟨y, hyB', hyx⟩
      exact Subtype.ext hyx ▸ hyB'
    exact ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMB'⟩, Grassmannian.ext hmapM⟩

private lemma card_filter_slice_le {F E : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup E] [Module F E] [Fintype E] (S : Submodule F E) (j : ℕ)
    [DecidablePred fun M : Grassmannian F j E ↦ M.submodule ≤ S] :
    (Finset.univ.filter (fun M : Grassmannian F j E ↦ M.submodule ≤ S)).card =
      qBinom (Fintype.card F) (Module.finrank F S) j := by
  classical
  rw [Finset.filter_congr_decidable, ← Submodule.card_le_and_finrank_eq S j]
  exact Finset.card_bij (fun M _ ↦ M.submodule)
    (fun M hM ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2,
      M.finrank_submodule⟩)
    (fun _ _ _ _ h ↦ Grassmannian.ext h)
    (fun b hb ↦ ⟨⟨b, ⟨Module.Finite.of_finite, (Finset.mem_filter.mp hb).2.2⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩, rfl⟩)

private lemma inclOpAdj_localWeight_apply {F E : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup E] [Module F E] [Fintype E] {k : ℕ} (hk : 1 ≤ k)
    (hU : Module.finrank F E = k + 1) (K_U : Submodule F E)
    [DecidablePred fun M : Grassmannian F 1 E ↦ M.submodule ≤ K_U]
    [DecidablePred fun B' : Grassmannian F k E ↦ K_U ≤ B'.submodule]
    (B' : Grassmannian F k E) :
    let q := Fintype.card F
    let r := Module.finrank F K_U
    let β : ℝ := -((qBinom q (r - 1) 1 : ℝ) / ((q : ℝ) ^ (r - 1) * (qBinom q k 1 : ℝ)))
    let δ : ℝ := ((q : ℝ) ^ (r - 1))⁻¹
    let v : Space F E 1 := WithLp.toLp 2 fun M ↦
      if r = 0 then (qBinom q k 1 : ℝ)⁻¹ else β + if M.submodule ≤ K_U then δ else 0
    inclOpAdj 1 k v B' = if K_U ≤ B'.submodule then 1 else 0 := by
  classical
  dsimp only
  set q := Fintype.card F
  set r := Module.finrank F K_U
  set β : ℝ := -((qBinom q (r - 1) 1 : ℝ) / ((q : ℝ) ^ (r - 1) * (qBinom q k 1 : ℝ)))
  set δ : ℝ := ((q : ℝ) ^ (r - 1))⁻¹
  let v : Space F E 1 := WithLp.toLp 2 fun M ↦
    if r = 0 then (qBinom q k 1 : ℝ)⁻¹ else β + if M.submodule ≤ K_U then δ else 0
  have hqk1_pos : (0 : ℝ) < (qBinom q k 1 : ℝ) := pos_qBinom_natCast q hk
  have hqr_pos : (0 : ℝ) < (q : ℝ) ^ (r - 1) :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) (r - 1)
  rw [inclOpAdj_apply_filter]
  rcases eq_or_ne r 0 with hr0 | hr_ne
  · have hKU_bot : K_U = ⊥ := Submodule.finrank_eq_zero.mp hr0
    have hconst :
        ∑ M ∈ Finset.univ.filter (fun M : Grassmannian F 1 E ↦ M.submodule ≤ B'.submodule),
          v M = ((Finset.univ.filter
            (fun M : Grassmannian F 1 E ↦ M.submodule ≤ B'.submodule)).card : ℝ) *
            (qBinom q k 1 : ℝ)⁻¹ := by
      simp [v, hr0]
    rw [hconst, card_filter_slice_le B'.submodule 1, B'.finrank_submodule, natCast_qBinom_real,
      mul_inv_cancel₀ hqk1_pos.ne']
    simp [hKU_bot]
  · have hv_eq :
        ∑ M ∈ Finset.univ.filter (fun M : Grassmannian F 1 E ↦ M.submodule ≤ B'.submodule),
          v M = (qBinom q k 1 : ℝ) * β +
            ((Finset.univ.filter
              (fun M : Grassmannian F 1 E ↦ M.submodule ≤ B'.submodule ⊓ K_U)).card : ℝ) * δ := by
      have h1 : ∀ M ∈ Finset.univ.filter (fun M : Grassmannian F 1 E ↦ M.submodule ≤ B'.submodule),
          v M = β + if M.submodule ≤ K_U then δ else 0 := fun M _ ↦ by
        simp [v, hr_ne]
      have hflt :
          (Finset.univ.filter (fun M : Grassmannian F 1 E ↦ M.submodule ≤ B'.submodule)).filter
            (fun M : Grassmannian F 1 E ↦ M.submodule ≤ K_U) =
            Finset.univ.filter (fun M : Grassmannian F 1 E ↦ M.submodule ≤ B'.submodule ⊓ K_U) := by
        ext M; simp [le_inf_iff]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        card_filter_slice_le B'.submodule 1, B'.finrank_submodule, natCast_qBinom_real,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hflt]
    rw [hv_eq, card_filter_slice_le (B'.submodule ⊓ K_U) 1, natCast_qBinom_real]
    by_cases hKB : K_U ≤ B'.submodule
    · simp only [hKB, ↓reduceIte]
      rw [inf_eq_right.mpr hKB]
      have hdual : qBinom (q : ℝ) r 1 = (q : ℝ) ^ (r - 1) + qBinom (q : ℝ) (r - 1) 1 := by
        have hd := qBinom_succ_succ_dual (q : ℝ) (r - 1) 0
        rw [Nat.sub_zero, qBinom_zero_right, mul_one, show r - 1 + 1 = r by omega] at hd
        exact hd
      rw [hdual]
      dsimp only [β, δ]
      field_simp [hqk1_pos.ne', hqr_pos.ne']
      ring
    · simp only [hKB, ↓reduceIte]
      have hinf_dim : Module.finrank F ↥(B'.submodule ⊓ K_U) = r - 1 := by
        have hlt : B'.submodule < B'.submodule ⊔ K_U :=
          lt_of_le_of_ne le_sup_left fun heq ↦ hKB (heq ▸ le_sup_right)
        have hlt_dim := Submodule.finrank_lt_finrank_of_lt hlt
        have hle_dim : Module.finrank F ↥(B'.submodule ⊔ K_U) ≤ Module.finrank F E :=
          Submodule.finrank_le _
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq B'.submodule K_U
        rw [B'.finrank_submodule] at hlt_dim
        rw [hU] at hle_dim
        rw [B'.finrank_submodule] at hmod
        omega
      rw [hinf_dim]
      dsimp only [β, δ]
      field_simp [hqk1_pos.ne', hqr_pos.ne']
      ring

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]

/-- **Total Line-Weight Normalization**: if $1 \le k \le \dim_F V$, `#ℱ = qBinom q (dim_F V - 1)
(k - 1)` for a $k$-uniform family $\mathcal{F}$, and `inclOpAdj 1 k y = sliceIndicator ℱ k`, then
$\sum_L y(L) = 1$. -/
theorem sum_line_weight_eq_one_middle {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Module.finrank F V)
    {ℱ : Finset (Submodule F V)} (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hcard : #ℱ = qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1))
    {y : Space F V 1} (hy : inclOpAdj 1 k y = sliceIndicator ℱ k) :
    (∑ L : Grassmannian F 1 V, y L) = 1 := by
  let e₀ : Space F V k := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hrhs : @inner ℝ (Space F V k) _ e₀ (sliceIndicator ℱ k) = (#ℱ : ℝ) := by
    rw [inner_space_eq_sum, ← sum_sliceIndicator_eq_card hsz]
    exact Finset.sum_congr rfl fun B _ ↦ one_mul _
  have hlhs : @inner ℝ (Space F V k) _ e₀ (inclOpAdj 1 k y) =
      (qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1) : ℝ) *
        ∑ L : Grassmannian F 1 V, y L := by
    rw [← inclOp_inner_eq, inner_space_eq_sum]
    have hconst (L : Grassmannian F 1 V) :
        inclOp 1 k e₀ L = (qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1) : ℝ) := by
      classical
      rw [inclOp_apply_filter]
      have h1 : ∑ B ∈ Finset.univ.filter (fun B : Grassmannian F k V ↦ L.submodule ≤ B.submodule),
          e₀ B = ((Finset.univ.filter
            (fun B : Grassmannian F k V ↦ L.submodule ≤ B.submodule)).card : ℝ) := by
        simp [e₀]
      rw [h1]
      have hc := Submodule.card_le_and_le_and_finrank_eq
        (le_top : L.submodule ≤ (⊤ : Submodule F V)) (k - 1)
      rw [finrank_top, L.finrank_submodule, show 1 + (k - 1) = k by omega] at hc
      rw [← natCast_qBinom_real, ← hc]
      norm_cast
      exact Finset.card_bij (fun B _ ↦ B.submodule)
        (fun B hB ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB).2,
          le_top, B.finrank_submodule⟩)
        (fun _ _ _ _ h ↦ Grassmannian.ext h)
        (fun b hb ↦ ⟨⟨b, ⟨Module.Finite.of_finite, (Finset.mem_filter.mp hb).2.2.2⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩, rfl⟩)
    simp_rw [hconst]
    rw [← Finset.mul_sum]
  rw [hy] at hlhs
  have heq : (qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1) : ℝ) *
      (∑ L : Grassmannian F 1 V, y L) =
      (qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1) : ℝ) * 1 := by
    rw [← hlhs, hrhs, hcard, natCast_qBinom_real, mul_one]
  exact mul_left_cancel₀ (pos_qBinom_natCast (Fintype.card F) (by omega)).ne' heq

/-- **Outside-Member Zero-Sum Law**: for every $A \in \mathcal{F}$ in an extremal $k$-uniform
family with `inclOpAdj 1 k y = sliceIndicator ℱ k`, the weights of all lines $L \not\le A$ sum to
$0$. -/
theorem sum_line_weight_not_le_eq_zero_middle {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Module.finrank F V)
    {ℱ : Finset (Submodule F V)} (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hcard : #ℱ = qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1))
    {y : Space F V 1} (hy : inclOpAdj 1 k y = sliceIndicator ℱ k)
    {A : Submodule F V} (hA : A ∈ ℱ)
    [DecidablePred fun L : Grassmannian F 1 V ↦ ¬ L.submodule ≤ A] :
    (∑ L ∈ Finset.univ.filter (fun L : Grassmannian F 1 V ↦ ¬ L.submodule ≤ A), y L) = 0 := by
  classical
  rw [Finset.filter_congr_decidable]
  have htot := sum_line_weight_eq_one_middle hk hkn hsz hcard hy
  let A_slice : Grassmannian F k V := ⟨A, ⟨Module.Finite.of_finite, hsz hA⟩⟩
  have hin :
      (∑ L ∈ Finset.univ.filter (fun L : Grassmannian F 1 V ↦ L.submodule ≤ A), y L) = 1 := by
    have h1 := congrArg (fun f : Space F V k ↦ f A_slice) hy
    dsimp only at h1
    rw [inclOpAdj_apply_filter, sliceIndicator_apply_of_mem hA] at h1
    change (∑ S ∈ Finset.univ.filter (fun S : Grassmannian F 1 V ↦ S.submodule ≤ A), y S) = 1 at h1
    rw [Finset.filter_congr_decidable] at h1 ⊢
    exact h1
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Grassmannian F 1 V)))
      (p := fun L : Grassmannian F 1 V ↦ L.submodule ≤ A) (f := fun L ↦ y L)
  linarith

/-- **Line-Degree Formula via Spectral Weights**: when $2 \le k \le \dim_F V$ and
`inclOpAdj 1 k y = sliceIndicator ℱ k` for a $k$-uniform family $\mathcal{F}$ of size
$\binom{\dim_F V - 1}{k - 1}_q$, the number of members of $\mathcal{F}$ containing a line $L_0$ is
$q^{k - 1} \binom{\dim_F V - 2}{k - 1}_q y(L_0) + \binom{\dim_F V - 2}{k - 2}_q$. -/
theorem card_filter_line_le_eq_weight_middle {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ Module.finrank F V) {ℱ : Finset (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hcard : #ℱ = qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1))
    {y : Space F V 1} (hy : inclOpAdj 1 k y = sliceIndicator ℱ k)
    (L₀ : Grassmannian F 1 V) [DecidablePred fun A : Submodule F V ↦ L₀.submodule ≤ A] :
    ((ℱ.filter (fun A : Submodule F V ↦ L₀.submodule ≤ A)).card : ℝ) =
      (Fintype.card F : ℝ) ^ (k - 1) *
          (qBinom (Fintype.card F) (Module.finrank F V - 2) (k - 1) : ℝ) * y L₀ +
        (qBinom (Fintype.card F) (Module.finrank F V - 2) (k - 2) : ℝ) := by
  classical
  rw [Finset.filter_congr_decidable]
  set q := Fintype.card F
  set m := Module.finrank F V
  have htot := sum_line_weight_eq_one_middle (by omega : 1 ≤ k) hkn hsz hcard hy
  have hlhs : ((ℱ.filter (fun A : Submodule F V ↦ L₀.submodule ≤ A)).card : ℝ) =
      ∑ B ∈ Finset.univ.filter (fun B : Grassmannian F k V ↦ L₀.submodule ≤ B.submodule),
        sliceIndicator ℱ k B := by
    simp_rw [sliceIndicator_apply_ite]
    rw [Finset.sum_boole, Finset.filter_filter]
    congr 1
    exact Finset.card_bij
      (fun A hA ↦ ⟨A, ⟨Module.Finite.of_finite, hsz (Finset.mem_filter.mp hA).1⟩⟩)
      (fun A hA ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2,
        (Finset.mem_filter.mp hA).1⟩)
      (fun _ _ _ _ h ↦ congrArg Grassmannian.submodule h)
      (fun B hB ↦ ⟨B.submodule,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).2.2, (Finset.mem_filter.mp hB).2.1⟩,
        Grassmannian.ext rfl⟩)
  have hswap :
      ∑ B ∈ Finset.univ.filter (fun B : Grassmannian F k V ↦ L₀.submodule ≤ B.submodule),
          sliceIndicator ℱ k B =
        ∑ L : Grassmannian F 1 V,
          ((Finset.univ.filter
            (fun B : Grassmannian F k V ↦
              L₀.submodule ≤ B.submodule ∧ L.submodule ≤ B.submodule)).card :
            ℝ) * y L := by
    have hw' (B : Grassmannian F k V) :
        sliceIndicator ℱ k B =
          ∑ L ∈ Finset.univ.filter (fun L : Grassmannian F 1 V ↦ L.submodule ≤ B.submodule),
            y L := by
      rw [← hy, inclOpAdj_apply_filter]
    simp_rw [hw', Finset.sum_filter]
    have h1 (B : Grassmannian F k V) :
        (if L₀.submodule ≤ B.submodule then
          ∑ L : Grassmannian F 1 V, if L.submodule ≤ B.submodule then y L else 0 else 0) =
        ∑ L : Grassmannian F 1 V,
          if L₀.submodule ≤ B.submodule ∧ L.submodule ≤ B.submodule then y L else 0 := by
      by_cases hLB : L₀.submodule ≤ B.submodule <;> simp [hLB]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hpair (L : Grassmannian F 1 V) :
      ((Finset.univ.filter
        (fun B : Grassmannian F k V ↦
          L₀.submodule ≤ B.submodule ∧ L.submodule ≤ B.submodule)).card : ℝ) =
      if L = L₀ then (qBinom q (m - 1) (k - 1) : ℝ) else (qBinom q (m - 2) (k - 2) : ℝ) := by
    by_cases hL : L = L₀
    · subst hL
      simp only [↓reduceIte]
      have hf : Finset.univ.filter
          (fun B : Grassmannian F k V ↦ L.submodule ≤ B.submodule ∧ L.submodule ≤ B.submodule) =
          Finset.univ.filter (fun B : Grassmannian F k V ↦ L.submodule ≤ B.submodule) := by
        ext B; simp
      rw [Finset.filter_congr_decidable, hf]
      have hc := Submodule.card_le_and_le_and_finrank_eq
        (le_top : L.submodule ≤ (⊤ : Submodule F V)) (k - 1)
      rw [finrank_top, L.finrank_submodule, show 1 + (k - 1) = k by omega] at hc
      rw [← natCast_qBinom_real, ← hc]
      norm_cast
      exact Finset.card_bij (fun B _ ↦ B.submodule)
        (fun B hB ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB).2,
          le_top, B.finrank_submodule⟩)
        (fun _ _ _ _ h ↦ Grassmannian.ext h)
        (fun b hb ↦ ⟨⟨b, ⟨Module.Finite.of_finite, (Finset.mem_filter.mp hb).2.2.2⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩, rfl⟩)
    · simp only [hL, ↓reduceIte]
      have hnot_le : ¬ L₀.submodule ≤ L.submodule := fun hle ↦
        hL (Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq hle
          (L₀.finrank_submodule.trans L.finrank_submodule.symm))).symm
      have hinf_lt : L₀.submodule ⊓ L.submodule < L₀.submodule :=
        lt_of_le_of_ne inf_le_left fun heq ↦ hnot_le (heq ▸ inf_le_right)
      have hinf_dim : Module.finrank F ↥(L₀.submodule ⊓ L.submodule) = 0 := by
        have hlt := Submodule.finrank_lt_finrank_of_lt hinf_lt
        rw [L₀.finrank_submodule] at hlt
        omega
      have hsup_dim : Module.finrank F ↥(L₀.submodule ⊔ L.submodule) = 2 := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq L₀.submodule L.submodule
        rw [L₀.finrank_submodule, L.finrank_submodule, hinf_dim, add_zero] at hmod
        exact hmod
      have hc := Submodule.card_le_and_le_and_finrank_eq
        (le_top : L₀.submodule ⊔ L.submodule ≤ (⊤ : Submodule F V)) (k - 2)
      rw [finrank_top, hsup_dim, show 2 + (k - 2) = k by omega] at hc
      rw [← natCast_qBinom_real, ← hc]
      norm_cast
      exact Finset.card_bij (fun B _ ↦ B.submodule)
        (fun B hB ↦ by
          have h := (Finset.mem_filter.mp hB).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sup_le h.1 h.2, le_top,
            B.finrank_submodule⟩)
        (fun _ _ _ _ h ↦ Grassmannian.ext h)
        (fun b hb ↦ by
          have h := (Finset.mem_filter.mp hb).2
          exact ⟨⟨b, ⟨Module.Finite.of_finite, h.2.2⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            le_sup_left.trans h.1, le_sup_right.trans h.1⟩, rfl⟩)
  rw [hlhs, hswap]
  simp_rw [hpair]
  have hterm (L : Grassmannian F 1 V) :
      (if L = L₀ then (qBinom q (m - 1) (k - 1) : ℝ) else (qBinom q (m - 2) (k - 2) : ℝ)) * y L =
        (if L = L₀ then ((qBinom q (m - 1) (k - 1) : ℝ) - (qBinom q (m - 2) (k - 2) : ℝ)) * y L₀
          else 0) + (qBinom q (m - 2) (k - 2) : ℝ) * y L := by
    by_cases h : L = L₀
    · simp [h]; ring
    · simp [h]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ L₀),
    ← Finset.mul_sum, htot, mul_one]
  have hcast : qBinom (q : ℝ) (m - 1) (k - 1) =
      (q : ℝ) ^ (k - 1) * qBinom (q : ℝ) (m - 2) (k - 1) + qBinom (q : ℝ) (m - 2) (k - 2) := by
    simpa [show m - 2 + 1 = m - 1 by omega, show k - 2 + 1 = k - 1 by omega] using
      qBinom_succ_succ (q : ℝ) (m - 2) (k - 2)
  rw [hcast]
  ring

/-- **Exact Local Line-Weight Formula on $(k + 1)$-Subspaces**: if $\dim_F V = 2k$ ($k \ge 1$),
`inclOpAdj 1 k y = sliceIndicator ℱ k` for an extremal $k$-uniform intersecting family
$\mathcal{F}$ of size $\binom{2k - 1}{k - 1}_q$, $U \le V$ has $\dim_F U = k + 1$ and meets
$\mathcal{F}$, and $K = \bigsqcap \{A \in \mathcal{F} \mid A \le U\}$ has dimension $r = \dim_F K$,
then for every line $L \le U$:
- if $r = 0$, $y(L) = \binom{k}{1}_q^{-1}$;
- if $r \ge 1$, $y(L) = -\frac{\binom{r - 1}{1}_q}{q^{r - 1} \binom{k}{1}_q} +
  \mathbf{1}_{L \le K} \, q^{-(r - 1)}$. -/
theorem line_weight_eq_of_finrank_succ_middle {k : ℕ} (hk : 1 ≤ k)
    (hdim : Module.finrank F V = 2 * k) {ℱ : Finset (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hint : Submodule.IsIntersectingFamily (ℱ : Set (Submodule F V)))
    (hcard : #ℱ = qBinom (Fintype.card F) (2 * k - 1) (k - 1))
    {y : Space F V 1} (hy : inclOpAdj 1 k y = sliceIndicator ℱ k)
    {U : Submodule F V} (hU : Module.finrank F U = k + 1)
    (hneU : ∃ A ∈ ℱ, A ≤ U)
    (L : Grassmannian F 1 V) (hLU : L.submodule ≤ U)
    [Decidable (L.submodule ≤ sInf {A : Submodule F V | A ∈ ℱ ∧ A ≤ U})] :
    let K := sInf {A : Submodule F V | A ∈ ℱ ∧ A ≤ U}
    let r := Module.finrank F K
    let q := Fintype.card F
    y L =
      if r = 0 then
        (qBinom q k 1 : ℝ)⁻¹
      else
        -((qBinom q (r - 1) 1 : ℝ) / ((q : ℝ) ^ (r - 1) * (qBinom q k 1 : ℝ))) +
          if L.submodule ≤ K then ((q : ℝ) ^ (r - 1))⁻¹ else 0 := by
  classical
  dsimp only
  set K := sInf {A : Submodule F V | A ∈ ℱ ∧ A ≤ U}
  set r := Module.finrank F K
  set q := Fintype.card F
  have hKU : K ≤ U := by
    obtain ⟨A₀, hA₀, hA₀U⟩ := hneU
    exact (sInf_le (show A₀ ∈ {A : Submodule F V | A ∈ ℱ ∧ A ≤ U} from ⟨hA₀, hA₀U⟩)).trans hA₀U
  let K_U : Submodule F U := K.comap U.subtype
  have hdim_KU : Module.finrank F K_U = r := (Submodule.comapSubtypeEquivOfLe hKU).finrank_eq
  let u : Space F U 1 := WithLp.toLp 2 fun M ↦ y (liftSubSlice U 1 M)
  have hu_apply (B' : Grassmannian F k U) :
      inclOpAdj 1 k u B' = if K_U ≤ B'.submodule then 1 else 0 := by
    rw [inclOpAdj_apply_filter]
    change (∑ M ∈ Finset.univ.filter (fun M : Grassmannian F 1 U ↦ M.submodule ≤ B'.submodule),
      y (liftSubSlice U 1 M)) = _
    have hyB : sliceIndicator ℱ k (liftSubSlice U k B') =
        ∑ N ∈ Finset.univ.filter
          (fun N : Grassmannian F 1 V ↦ N.submodule ≤ (liftSubSlice U k B').submodule), y N := by
      rw [← hy, inclOpAdj_apply_filter]
    rw [sum_filter_liftSubSlice U B' (fun N ↦ y N), ← hyB, sliceIndicator_apply_ite]
    have hmem_iff := Submodule.mem_iff_sInf_le_of_finrank_succ_middle hk hdim hsz hint hcard hU
      hneU (Submodule.map_subtype_le U B'.submodule) (liftSubSlice U k B').finrank_submodule
    have hle_iff : K ≤ (liftSubSlice U k B').submodule ↔ K_U ≤ B'.submodule := by
      refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
      · have hxK : (x : V) ∈ K := hx
        rcases Submodule.mem_map.mp (h hxK) with ⟨z, hzB', hzx⟩
        exact Subtype.ext hzx ▸ hzB'
      · have hmap := Submodule.map_mono (f := U.subtype) h
        rwa [Submodule.map_comap_eq, U.range_subtype, inf_eq_right.mpr hKU] at hmap
    by_cases hKB : K_U ≤ B'.submodule
    · have hm : (liftSubSlice U k B').submodule ∈ ℱ := hmem_iff.mpr (hle_iff.mpr hKB)
      simp [hKB, hm]
    · have hm : (liftSubSlice U k B').submodule ∉ ℱ := fun h ↦ hKB (hle_iff.mp (hmem_iff.mp h))
      simp [hKB, hm]
  set β : ℝ := -((qBinom q (r - 1) 1 : ℝ) / ((q : ℝ) ^ (r - 1) * (qBinom q k 1 : ℝ)))
  set δ : ℝ := ((q : ℝ) ^ (r - 1))⁻¹
  let v : Space F U 1 := WithLp.toLp 2 fun M ↦
    if r = 0 then (qBinom q k 1 : ℝ)⁻¹ else β + if M.submodule ≤ K_U then δ else 0
  have huv_adj : inclOpAdj (F := F) (V := U) 1 k u = inclOpAdj (F := F) (V := U) 1 k v := by
    ext B'
    rw [hu_apply B']
    have hv := inclOpAdj_localWeight_apply hk hU K_U B'
    dsimp only at hv
    simpa [v, β, δ, hdim_KU, r, q] using hv.symm
  have huv : u = v := inclOpAdj_one_injective hk (by omega : k + 1 ≤ Module.finrank F U) huv_adj
  let L_U : Grassmannian F 1 U :=
    ⟨L.submodule.comap U.subtype, ⟨Module.Finite.of_finite,
      (Submodule.comapSubtypeEquivOfLe hLU).finrank_eq.trans L.finrank_submodule⟩⟩
  have hlift_L : liftSubSlice U 1 L_U = L := by
    apply Grassmannian.ext
    change (L.submodule.comap U.subtype).map U.subtype = L.submodule
    rw [Submodule.map_comap_eq, U.range_subtype, inf_eq_right.mpr hLU]
  have heval : u L_U = v L_U := congrArg (fun f : Space F U 1 ↦ f L_U) huv
  change y (liftSubSlice U 1 L_U) =
    (if r = 0 then (qBinom q k 1 : ℝ)⁻¹ else β + if L_U.submodule ≤ K_U then δ else 0) at heval
  rw [hlift_L] at heval
  have hLK_iff : L_U.submodule ≤ K_U ↔ L.submodule ≤ K :=
    ⟨fun h x hx ↦ h (show (⟨x, hLU hx⟩ : U) ∈ L_U.submodule from hx), fun h _ hx ↦ h hx⟩
  rw [heval]
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte]
  · simp only [hr0, ↓reduceIte]
    congr 1
    by_cases hLK : L.submodule ≤ K
    · have hLK' : L_U.submodule ≤ K_U := hLK_iff.mpr hLK
      have hLK_raw : L.submodule ≤ sInf {A : Submodule F V | A ∈ ℱ ∧ A ≤ U} := hLK
      simp only [hLK_raw, hLK', ↓reduceIte, δ]
    · have hLK' : ¬ L_U.submodule ≤ K_U := fun h ↦ hLK (hLK_iff.mp h)
      have hLK_raw : ¬ L.submodule ≤ sInf {A : Submodule F V | A ∈ ℱ ∧ A ≤ U} := hLK
      simp only [hLK_raw, hLK', ↓reduceIte]

end MiddleWeights

end GrassmannScheme

/-! ### 3. Complete middle-dimension (`dim_F V = 2k`) star-or-hyperplane classification -/

namespace Submodule

section MiddleClassification

private lemma pos_qBinom_real_sub (q : ℕ) {n r : ℕ} (hr : r ≤ n) :
    (0 : ℝ) < qBinom (q : ℝ) n r := by
  have h : ((qBinom q n r : ℕ) : ℝ) = qBinom (q : ℝ) n r :=
    RingHom.map_qBinom (Nat.castRingHom ℝ) q n r
  rw [← h]
  exact Nat.cast_pos.mpr (Nat.qBinom_pos q hr)

private lemma finrank_sup_line_eq_succ {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {k : ℕ} {A : Submodule F V}
    (hA : Module.finrank F A = k) (L : Grassmannian F 1 V) (hnot : ¬ L.submodule ≤ A) :
    Module.finrank F ↥(A ⊔ L.submodule) = k + 1 := by
  have hlt : L.submodule ⊓ A < L.submodule :=
    lt_of_le_of_ne inf_le_left fun heq ↦ hnot (heq ▸ inf_le_right)
  have hlt_dim := finrank_lt_finrank_of_lt hlt
  have hmod := finrank_sup_add_finrank_inf_eq A L.submodule
  rw [L.finrank_submodule] at hlt_dim
  rw [hA, L.finrank_submodule, inf_comm] at hmod
  omega

private lemma exists_line_not_le_of_finrank_lt {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {A : Submodule F V}
    (hlt : Module.finrank F A < Module.finrank F V) :
    ∃ L : Grassmannian F 1 V, ¬ L.submodule ≤ A := by
  have hnot_top : ¬ (⊤ : Submodule F V) ≤ A := fun htop ↦ by
    have hle := finrank_mono htop
    rw [finrank_top] at hle
    omega
  obtain ⟨v, -, hvA⟩ := not_le_iff_exists_mem_notMem.mp hnot_top
  have hv0 : v ≠ 0 := fun h0 ↦ hvA (h0 ▸ A.zero_mem)
  exact ⟨⟨F ∙ v, inferInstance, finrank_span_singleton hv0⟩,
    fun hle ↦ hvA (hle (mem_span_singleton_self v))⟩

private lemma local_weight_dichotomy_middle {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] {k : ℕ} (hk2 : 2 ≤ k)
    (hdim : Module.finrank F V = 2 * k) {ℱ : Finset (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hint : IsIntersectingFamily (ℱ : Set (Submodule F V)))
    (hcard : #ℱ = qBinom (Fintype.card F) (2 * k - 1) (k - 1))
    {y : GrassmannScheme.Space F V 1}
    (hy : GrassmannScheme.inclOpAdj 1 k y = GrassmannScheme.sliceIndicator ℱ k)
    (hex1 : ∀ U : Submodule F V, Module.finrank F U = k + 1 → (∃ A ∈ ℱ, A ≤ U) →
      Module.finrank F ↥(sInf {A : Submodule F V | A ∈ ℱ ∧ A ≤ U}) ≠ 1)
    {A : Submodule F V} (hA : A ∈ ℱ) (L : Grassmannian F 1 V) (hnot : ¬ L.submodule ≤ A) :
    (Module.finrank F ↥(sInf {B : Submodule F V | B ∈ ℱ ∧ B ≤ A ⊔ L.submodule}) = 0 ∧
      y L = (qBinom (Fintype.card F) k 1 : ℝ)⁻¹) ∨
    (2 ≤ Module.finrank F ↥(sInf {B : Submodule F V | B ∈ ℱ ∧ B ≤ A ⊔ L.submodule}) ∧
      y L < 0) := by
  classical
  have hk : 1 ≤ k := by omega
  set q := Fintype.card F
  set U := A ⊔ L.submodule
  have hU : Module.finrank F U = k + 1 := finrank_sup_line_eq_succ (hsz hA) L hnot
  have hneU : ∃ B ∈ ℱ, B ≤ U := ⟨A, hA, le_sup_left⟩
  set K := sInf {B : Submodule F V | B ∈ ℱ ∧ B ≤ U}
  set r := Module.finrank F K
  have hKA : K ≤ A := sInf_le ⟨hA, le_sup_left⟩
  have hnotLK : ¬ L.submodule ≤ K := fun hLK ↦ hnot (hLK.trans hKA)
  have hr_ne1 : r ≠ 1 := hex1 U hU hneU
  have hloc := GrassmannScheme.line_weight_eq_of_finrank_succ_middle hk hdim hsz hint hcard hy hU
    hneU L le_sup_right
  dsimp only at hloc
  rcases eq_or_ne r 0 with hr0 | hr0
  · left
    exact ⟨hr0, by simpa [K, r, hr0] using hloc⟩
  · right
    have hr2 : 2 ≤ r := by omega
    refine ⟨hr2, ?_⟩
    have hloc' : y L = -((qBinom q (r - 1) 1 : ℝ) /
        ((q : ℝ) ^ (r - 1) * (qBinom q k 1 : ℝ))) := by
      simpa [K, r, hr0, hnotLK] using hloc
    rw [hloc', Left.neg_neg_iff]
    exact div_pos (pos_qBinom_real_sub q (by omega : 1 ≤ r - 1))
      (mul_pos (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _) (pos_qBinom_real_sub q hk))

private lemma line_weight_eq_inv_of_le_mem_middle {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] {k : ℕ} (hk2 : 2 ≤ k)
    (hdim : Module.finrank F V = 2 * k) {ℱ : Finset (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hint : IsIntersectingFamily (ℱ : Set (Submodule F V)))
    (hcard : #ℱ = qBinom (Fintype.card F) (2 * k - 1) (k - 1))
    {y : GrassmannScheme.Space F V 1}
    (hy : GrassmannScheme.inclOpAdj 1 k y = GrassmannScheme.sliceIndicator ℱ k)
    (hex1 : ∀ U : Submodule F V, Module.finrank F U = k + 1 → (∃ A ∈ ℱ, A ≤ U) →
      Module.finrank F ↥(sInf {A : Submodule F V | A ∈ ℱ ∧ A ≤ U}) ≠ 1)
    {A : Submodule F V} (hA : A ∈ ℱ) (M : Grassmannian F 1 V) (hMA : M.submodule ≤ A) :
    y M = (qBinom (Fintype.card F) k 1 : ℝ)⁻¹ := by
  classical
  have hk : 1 ≤ k := by omega
  have hcard' : #ℱ = qBinom (Fintype.card F) (Module.finrank F V - 1) (k - 1) := by rwa [hdim]
  have hsum0 := GrassmannScheme.sum_line_weight_not_le_eq_zero_middle hk (by omega) hsz hcard' hy hA
  obtain ⟨L₁, hL₁⟩ := exists_line_not_le_of_finrank_lt (A := A) (by rw [hdim, hsz hA]; omega)
  have hex_r0 : ∃ L : Grassmannian F 1 V, ¬ L.submodule ≤ A ∧
      Module.finrank F ↥(sInf {B : Submodule F V | B ∈ ℱ ∧ B ≤ A ⊔ L.submodule}) = 0 := by
    by_contra! hall_neg
    have hneg : ∑ L ∈ Finset.univ.filter
        (fun L : Grassmannian F 1 V ↦ ¬ L.submodule ≤ A), y L < 0 := by
      refine Finset.sum_neg (fun L hL ↦ ?_)
        ⟨L₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL₁⟩⟩
      have hnot := (Finset.mem_filter.mp hL).2
      rcases local_weight_dichotomy_middle hk2 hdim hsz hint hcard hy hex1 hA L hnot with
        ⟨hr0, -⟩ | ⟨-, hwlt⟩
      · exact absurd hr0 (hall_neg L hnot)
      · exact hwlt
    linarith
  obtain ⟨L₀, hL₀not, hr0⟩ := hex_r0
  set U₀ := A ⊔ L₀.submodule
  have hU₀ : Module.finrank F U₀ = k + 1 := finrank_sup_line_eq_succ (hsz hA) L₀ hL₀not
  have hneU₀ : ∃ B ∈ ℱ, B ≤ U₀ := ⟨A, hA, le_sup_left⟩
  have hloc := GrassmannScheme.line_weight_eq_of_finrank_succ_middle hk hdim hsz hint hcard hy hU₀
    hneU₀ M (hMA.trans le_sup_left)
  dsimp only at hloc
  simpa [U₀, hr0] using hloc

private lemma union_add_mem_of_local_weight_middle {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] {k : ℕ} (hk2 : 2 ≤ k)
    (hdim : Module.finrank F V = 2 * k) {ℱ : Finset (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hint : IsIntersectingFamily (ℱ : Set (Submodule F V)))
    (hcard : #ℱ = qBinom (Fintype.card F) (2 * k - 1) (k - 1))
    {y : GrassmannScheme.Space F V 1}
    (hy : GrassmannScheme.inclOpAdj 1 k y = GrassmannScheme.sliceIndicator ℱ k)
    (hex1 : ∀ U : Submodule F V, Module.finrank F U = k + 1 → (∃ A ∈ ℱ, A ≤ U) →
      Module.finrank F ↥(sInf {A : Submodule F V | A ∈ ℱ ∧ A ≤ U}) ≠ 1)
    {v₁ v₂ : V} (hv₁ : ∃ A ∈ ℱ, v₁ ∈ A) (hv₂ : ∃ A ∈ ℱ, v₂ ∈ A) :
    ∃ A ∈ ℱ, v₁ + v₂ ∈ A := by
  classical
  have hk : 1 ≤ k := by omega
  have hwPos : (0 : ℝ) < (qBinom (Fintype.card F) k 1 : ℝ)⁻¹ :=
    inv_pos.mpr (pos_qBinom_real_sub (Fintype.card F) hk)
  rcases hv₁ with ⟨A₁, hA₁, hx⟩
  rcases hv₂ with ⟨A₂, hA₂, hv₂'⟩
  by_cases hv₂₁ : v₂ ∈ A₁
  · exact ⟨A₁, hA₁, A₁.add_mem hx hv₂₁⟩
  · have hv₂0 : v₂ ≠ 0 := fun h0 ↦ hv₂₁ (h0 ▸ A₁.zero_mem)
    let L₂ : Grassmannian F 1 V :=
      ⟨F ∙ v₂, ⟨Module.Finite.of_finite, finrank_span_singleton hv₂0⟩⟩
    have hL₂_le_A₂ : L₂.submodule ≤ A₂ := span_le.mpr (Set.singleton_subset_iff.mpr hv₂')
    have hnot_L₂_A₁ : ¬ L₂.submodule ≤ A₁ := fun hle ↦
      hv₂₁ (hle (mem_span_singleton_self v₂))
    have hwL₂ := line_weight_eq_inv_of_le_mem_middle hk2 hdim hsz hint hcard hy hex1 hA₂ L₂
      hL₂_le_A₂
    have hr0 : Module.finrank F
        ↥(sInf {B : Submodule F V | B ∈ ℱ ∧ B ≤ A₁ ⊔ L₂.submodule}) = 0 := by
      rcases local_weight_dichotomy_middle hk2 hdim hsz hint hcard hy hex1 hA₁ L₂ hnot_L₂_A₁ with
        ⟨hr0, -⟩ | ⟨-, hwlt⟩
      · exact hr0
      · linarith
    set U := A₁ ⊔ L₂.submodule
    have hU : Module.finrank F U = k + 1 := finrank_sup_line_eq_succ (hsz hA₁) L₂ hnot_L₂_A₁
    have hneU : ∃ B ∈ ℱ, B ≤ U := ⟨A₁, hA₁, le_sup_left⟩
    have hK_bot : sInf {B : Submodule F V | B ∈ ℱ ∧ B ≤ U} = ⊥ := finrank_eq_zero.mp hr0
    have hxyU : v₁ + v₂ ∈ U :=
      U.add_mem (mem_sup_left hx) (mem_sup_right (mem_span_singleton_self v₂))
    let uSub : Submodule F V := F ∙ (v₁ + v₂)
    have huU : uSub ≤ U := span_le.mpr (Set.singleton_subset_iff.mpr hxyU)
    have hu_dim : Module.finrank F uSub ≤ 1 := by
      rcases eq_or_ne (v₁ + v₂) 0 with h0 | hne
      · have hubot : uSub = ⊥ := by simp [uSub, h0]
        rw [hubot, finrank_bot]
        omega
      · simp [uSub, finrank_span_singleton hne]
    have hcardC : 0 < (Finset.univ.filter (fun C : Submodule F V ↦
        uSub ≤ C ∧ C ≤ U ∧
          Module.finrank F C =
            Module.finrank F uSub + (k - Module.finrank F uSub))).card := by
      rw [card_le_and_le_and_finrank_eq huU (k - Module.finrank F uSub), hU]
      exact Nat.qBinom_pos (Fintype.card F) (by omega)
    obtain ⟨C, hC⟩ := Finset.card_pos.mp hcardC
    have hCf := (Finset.mem_filter.mp hC).2
    have hCk : Module.finrank F C = k := by omega
    have hCmem : C ∈ ℱ := (mem_iff_sInf_le_of_finrank_succ_middle hk hdim hsz hint hcard
      hU hneU hCf.2.1 hCk).mpr (hK_bot ▸ bot_le)
    exact ⟨C, hCmem, hCf.1 (mem_span_singleton_self (v₁ + v₂))⟩

private lemma exists_hyperplane_of_forall_local_finrank_ne_one {F V : Type*} [DivisionRing F]
    [Fintype F] [AddCommGroup V] [Module F V] [Fintype V] {k : ℕ} (hk2 : 2 ≤ k)
    (hdim : Module.finrank F V = 2 * k) {ℱ : Finset (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hint : IsIntersectingFamily (ℱ : Set (Submodule F V)))
    (hcard : #ℱ = qBinom (Fintype.card F) (2 * k - 1) (k - 1))
    {y : GrassmannScheme.Space F V 1}
    (hy : GrassmannScheme.inclOpAdj 1 k y = GrassmannScheme.sliceIndicator ℱ k)
    (hex1 : ∀ U : Submodule F V, Module.finrank F U = k + 1 → (∃ A ∈ ℱ, A ≤ U) →
      Module.finrank F ↥(sInf {A : Submodule F V | A ∈ ℱ ∧ A ≤ U}) ≠ 1) :
    ∃ Y : Submodule F V, Module.finrank F Y = 2 * k - 1 ∧ ∀ ⦃A⦄, A ∈ ℱ → A ≤ Y := by
  classical
  have hk : 1 ≤ k := by omega
  set q := Fintype.card F
  have hcard' : #ℱ = qBinom q (Module.finrank F V - 1) (k - 1) := by rwa [hdim]
  have hwPos : (0 : ℝ) < (qBinom q k 1 : ℝ)⁻¹ := inv_pos.mpr (pos_qBinom_real_sub q hk)
  have hℱ_pos : 0 < #ℱ := by
    rw [hcard]
    exact Nat.qBinom_pos q (by omega)
  obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp hℱ_pos
  have hex_neg_line : ∃ L : Grassmannian F 1 V, y L < 0 := by
    have hsum0 :=
      GrassmannScheme.sum_line_weight_not_le_eq_zero_middle hk (by omega) hsz hcard' hy hA₀
    obtain ⟨L₁, hL₁⟩ := exists_line_not_le_of_finrank_lt (A := A₀) (by rw [hdim, hsz hA₀]; omega)
    by_contra! hall_nonneg
    have hpos_sum : 0 < ∑ L ∈ Finset.univ.filter
        (fun L : Grassmannian F 1 V ↦ ¬ L.submodule ≤ A₀), y L := by
      refine Finset.sum_pos (fun L hL ↦ ?_)
        ⟨L₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL₁⟩⟩
      rcases local_weight_dichotomy_middle hk2 hdim hsz hint hcard hy hex1 hA₀ L
          (Finset.mem_filter.mp hL).2 with ⟨-, hweq⟩ | ⟨-, hwlt⟩
      · exact hweq ▸ hwPos
      · linarith [hall_nonneg L]
    linarith
  let Y : Submodule F V :=
    { carrier := { v : V | ∃ A ∈ ℱ, v ∈ A }
      zero_mem' := ⟨A₀, hA₀, A₀.zero_mem⟩
      smul_mem' := fun c _ ⟨A, hA, hv⟩ ↦ ⟨A, hA, A.smul_mem c hv⟩
      add_mem' := fun hv₁ hv₂ ↦
        union_add_mem_of_local_weight_middle hk2 hdim hsz hint hcard hy hex1 hv₁ hv₂ }
  have hAY : ∀ ⦃A⦄, A ∈ ℱ → A ≤ Y := fun A hA v hv ↦ ⟨A, hA, hv⟩
  have hY_ne_top : Y ≠ ⊤ := by
    obtain ⟨L_neg, hw_neg⟩ := hex_neg_line
    intro hY_top
    have hnot_bot : ¬ L_neg.submodule ≤ ⊥ := fun hle ↦ by
      have := finrank_mono hle
      rw [L_neg.finrank_submodule, finrank_bot] at this
      omega
    obtain ⟨z, hzL, hz0⟩ := not_le_iff_exists_mem_notMem.mp hnot_bot
    have hz_ne : z ≠ 0 := by simpa using hz0
    have hzY : z ∈ Y := hY_top ▸ trivial
    rcases hzY with ⟨A, hA, hzA⟩
    have hL_eq : L_neg.submodule = F ∙ z := (eq_of_le_of_finrank_eq
      (span_le.mpr (Set.singleton_subset_iff.mpr hzL))
      ((finrank_span_singleton hz_ne).trans L_neg.finrank_submodule.symm)).symm
    have hL_le_A : L_neg.submodule ≤ A :=
      hL_eq ▸ span_le.mpr (Set.singleton_subset_iff.mpr hzA)
    linarith [line_weight_eq_inv_of_le_mem_middle hk2 hdim hsz hint hcard hy hex1 hA L_neg hL_le_A]
  have hY_le : Module.finrank F Y ≤ 2 * k - 1 := by
    have hlt := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hY_ne_top)
    rw [finrank_top, hdim] at hlt
    omega
  have hcard_le : qBinom q (2 * k - 1) k ≤ qBinom q (Module.finrank F Y) k := by
    have hsub : ℱ ⊆ Finset.univ.filter
        (fun A : Submodule F V ↦ A ≤ Y ∧ Module.finrank F A = k) :=
      fun A hA ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAY hA, hsz hA⟩
    have hle := Finset.card_le_card hsub
    have hsymm : qBinom q (2 * k - 1) (k - 1) = qBinom q (2 * k - 1) k := by
      simpa [show 2 * k - 1 - k = k - 1 by omega] using qBinom_symm q (by omega : k ≤ 2 * k - 1)
    rw [card_le_and_finrank_eq Y k, hcard, hsymm] at hle
    exact hle
  have hY_eq : Module.finrank F Y = 2 * k - 1 := by
    rcases lt_or_eq_of_le hY_le with hlt | heq
    · exact absurd hcard_le
        (not_le_of_gt (qBinom_lt_of_lt_left_nat Fintype.card_pos hk (by omega) hlt))
    · exact heq
  exact ⟨Y, hY_eq, hAY⟩

/-- **Middle-Dimension Equality Rigidity (`dim_F V = 2k`)**: over any finite division ring $F$ of
cardinality $q = |F|$ and finite-dimensional $F$-vector space $V$ of dimension $\dim_F V = 2k$
($k \ge 1$), every $k$-uniform intersecting family $\mathcal{F}$ of cardinality
$\binom{2k - 1}{k - 1}_q$ either contains a common $1$-dimensional line $L \le V$ (a star) or lies
inside a $(2k - 1)$-dimensional hyperplane $Y \le V$ (a hyperplane co-star). -/
theorem isStar_or_exists_hyperplane_of_card_eq_middle {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ} (hk : 1 ≤ k)
    (hdim : Module.finrank F V = 2 * k) {ℱ : Finset (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hint : IsIntersectingFamily (ℱ : Set (Submodule F V)))
    (hcard : #ℱ = qBinom (Fintype.card F) (2 * k - 1) (k - 1)) :
    (∃ L : Submodule F V, Module.finrank F L = 1 ∧ ∀ ⦃A⦄, A ∈ ℱ → L ≤ A) ∨
      (∃ Y : Submodule F V, Module.finrank F Y = 2 * k - 1 ∧ ∀ ⦃A⦄, A ∈ ℱ → A ≤ Y) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have h1 : #ℱ = 1 := by simpa using hcard
    obtain ⟨L, rfl⟩ := Finset.card_eq_one.mp h1
    exact Or.inl ⟨L, hsz (Finset.mem_singleton_self L),
      fun _ hA ↦ (Finset.mem_singleton.mp hA).symm.le⟩
  · set q := Fintype.card F
    have hcard' : #ℱ = qBinom q (Module.finrank F V - 1) (k - 1) := by rwa [hdim]
    have hmem1 :=
      GrassmannScheme.sliceIndicator_mem_inclSubspace_one_of_card_eq hk (by omega) hsz hint hcard'
    obtain ⟨y, hy⟩ := GrassmannScheme.mem_inclSubspace_iff.mp hmem1
    by_cases hex1 : ∃ U : Submodule F V, Module.finrank F U = k + 1 ∧ (∃ A ∈ ℱ, A ≤ U) ∧
        Module.finrank F ↥(sInf {A : Submodule F V | A ∈ ℱ ∧ A ≤ U}) = 1
    · obtain ⟨U, hU, hneU, hr1⟩ := hex1
      set K := sInf {A : Submodule F V | A ∈ ℱ ∧ A ≤ U}
      have hKU : K ≤ U := by
        obtain ⟨A₀, hA₀, hA₀U⟩ := hneU
        exact (sInf_le (show A₀ ∈ {A : Submodule F V | A ∈ ℱ ∧ A ≤ U} from ⟨hA₀, hA₀U⟩)).trans hA₀U
      let L_U : Grassmannian F 1 V := ⟨K, inferInstance, hr1⟩
      have hy1 : y L_U = 1 := by
        have hloc :=
          GrassmannScheme.line_weight_eq_of_finrank_succ_middle hk hdim hsz hint hcard hy hU
            hneU L_U hKU
        dsimp only at hloc
        rw [hr1, show L_U.submodule = K from rfl] at hloc
        simpa [-le_sInf_iff,
          show K ≤ sInf {A : Submodule F V | A ∈ ℱ ∧ A ≤ U} from le_rfl] using hloc
      have hdeg :=
        GrassmannScheme.card_filter_line_le_eq_weight_middle hk2 (by omega) hsz hcard' hy L_U
      rw [hy1, mul_one, hdim] at hdeg
      have hpascal : qBinom (q : ℝ) (2 * k - 1) (k - 1) =
          (q : ℝ) ^ (k - 1) * qBinom (q : ℝ) (2 * k - 2) (k - 1) +
            qBinom (q : ℝ) (2 * k - 2) (k - 2) := by
        simpa [show 2 * k - 2 + 1 = 2 * k - 1 by omega, show k - 2 + 1 = k - 1 by omega] using
          qBinom_succ_succ (q : ℝ) (2 * k - 2) (k - 2)
      have hmap : ((qBinom q (2 * k - 1) (k - 1) : ℕ) : ℝ) =
          qBinom (q : ℝ) (2 * k - 1) (k - 1) :=
        RingHom.map_qBinom (Nat.castRingHom ℝ) q (2 * k - 1) (k - 1)
      have hdeg_nat : (ℱ.filter (fun A : Submodule F V ↦ K ≤ A)).card = #ℱ := by
        have hcast : ((ℱ.filter (fun A : Submodule F V ↦ K ≤ A)).card : ℝ) =
            ((qBinom q (2 * k - 1) (k - 1) : ℕ) : ℝ) := by
          rw [hmap, hpascal]
          change ((ℱ.filter (fun A : Submodule F V ↦ K ≤ A)).card : ℝ) = _ at hdeg
          rw [Finset.filter_congr_decidable] at hdeg ⊢
          exact hdeg
        rw [hcard]
        exact Nat.cast_inj.mp hcast
      have hall := Finset.filter_card_eq hdeg_nat
      exact Or.inl ⟨K, hr1, fun A hA ↦ hall A hA⟩
    · push Not at hex1
      exact Or.inr (exists_hyperplane_of_forall_local_finrank_ne_one hk2 hdim hsz hint hcard hy
        hex1)

/-- `Nat.card` cardinality of `Submodule.hyperplaneSubspaceSet H k` over any finite division ring
$F$ and finite-dimensional space $V$. -/
theorem natCard_hyperplaneSubspaceSet {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (H : Submodule F V) (k : ℕ) :
    Nat.card (hyperplaneSubspaceSet H k) = qBinom (Nat.card F) (Module.finrank F H) k := by
  rw [← natCard_le_and_finrank_eq H k]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun A ↦ mem_hyperplaneSubspaceSet_iff)

/-- **Complete Middle-Dimension Equality Classification (`Finset` form)**: when $\dim_F V = 2k$
($k \ge 1$) over a finite division ring $F$, a $k$-uniform intersecting family
`ℱ : Finset (Submodule F V)` has cardinality $\binom{2k - 1}{k - 1}_{|F|}$ if and only if either
$\mathcal{F}$ consists of all $k$-subspaces containing a fixed $1$-dimensional line $L \le V$, or
$\mathcal{F}$ consists of all $k$-subspaces contained in a fixed $(2k - 1)$-dimensional hyperplane
$Y \le V$. -/
theorem card_eq_qBinom_middle_iff {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ} (hk : 1 ≤ k)
    (hdim : Module.finrank F V = 2 * k) {ℱ : Finset (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hint : IsIntersectingFamily (ℱ : Set (Submodule F V))) :
    #ℱ = qBinom (Nat.card F) (2 * k - 1) (k - 1) ↔
      (∃ L : Submodule F V, Module.finrank F L = 1 ∧
        ∀ A, A ∈ ℱ ↔ L ≤ A ∧ Module.finrank F A = k) ∨
      (∃ Y : Submodule F V, Module.finrank F Y = 2 * k - 1 ∧
        ∀ A, A ∈ ℱ ↔ A ≤ Y ∧ Module.finrank F A = k) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card]
  refine ⟨fun hcard ↦ ?_, fun h ↦ ?_⟩
  · rcases isStar_or_exists_hyperplane_of_card_eq_middle hk hdim hsz hint hcard with
      ⟨L, hL, hLA⟩ | ⟨Y, hY, hAY⟩
    · left
      have heq : ℱ = Finset.univ.filter
          (fun A : Submodule F V ↦ L ≤ A ∧ Module.finrank F A = k) :=
        Finset.eq_of_subset_of_card_le
          (fun A hA ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLA hA, hsz hA⟩)
          (by rw [card_filter_starSubspace hL hk, hdim, hcard])
      exact ⟨L, hL, fun A ↦ by simp [heq]⟩
    · right
      have heq : ℱ = Finset.univ.filter
          (fun A : Submodule F V ↦ A ≤ Y ∧ Module.finrank F A = k) :=
        Finset.eq_of_subset_of_card_le
          (fun A hA ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAY hA, hsz hA⟩)
          (by rw [card_filter_hyperplaneSubspace hk hdim hY, hdim, hcard])
      exact ⟨Y, hY, fun A ↦ by simp [heq]⟩
  · rcases h with ⟨L, hL, hiff⟩ | ⟨Y, hY, hiff⟩
    · have heq : ℱ = Finset.univ.filter
          (fun A : Submodule F V ↦ L ≤ A ∧ Module.finrank F A = k) := by
        ext A; simp [hiff A]
      rw [heq, card_filter_starSubspace hL hk, hdim]
    · have heq : ℱ = Finset.univ.filter
          (fun A : Submodule F V ↦ A ≤ Y ∧ Module.finrank F A = k) := by
        ext A; simp [hiff A]
      rw [heq, card_filter_hyperplaneSubspace hk hdim hY, hdim]

/-- **Complete Middle-Dimension Equality Classification (`Set` / `Nat.card` form)**: when
$\dim_F V = 2k$ ($k \ge 1$) over a finite division ring $F$, a $k$-uniform intersecting family
`ℱ : Set (Submodule F V)` satisfies `Nat.card ℱ = qBinom (Nat.card F) (2 * k - 1) (k - 1)` if and
only if `ℱ = starSubspaceSet L k` for a line $L$ ($\dim_F L = 1$) or
`ℱ = hyperplaneSubspaceSet Y k` for a hyperplane $Y$ ($\dim_F Y = 2k - 1$). -/
theorem natCard_eq_qBinom_middle_iff {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ} (hk : 1 ≤ k)
    (hdim : Module.finrank F V = 2 * k) {ℱ : Set (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k) (hint : IsIntersectingFamily ℱ) :
    Nat.card ℱ = qBinom (Nat.card F) (2 * k - 1) (k - 1) ↔
      (∃ L : Submodule F V, Module.finrank F L = 1 ∧ ℱ = starSubspaceSet L k) ∨
      (∃ Y : Submodule F V, Module.finrank F Y = 2 * k - 1 ∧ ℱ = hyperplaneSubspaceSet Y k) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  let ℱ' : Finset (Submodule F V) := ℱ.toFinset
  have hsz' : ∀ ⦃A⦄, A ∈ ℱ' → Module.finrank F A = k := fun A hA ↦ hsz (Set.mem_toFinset.mp hA)
  have hint' : IsIntersectingFamily (ℱ' : Set (Submodule F V)) := by rwa [Set.coe_toFinset]
  have hcard_eq : Nat.card ℱ = #ℱ' := by rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  rw [hcard_eq, card_eq_qBinom_middle_iff hk hdim hsz' hint']
  refine or_congr ⟨fun ⟨L, hL, hiff⟩ ↦ ⟨L, hL, ?_⟩, fun ⟨L, hL, hEq⟩ ↦ ⟨L, hL, ?_⟩⟩
    ⟨fun ⟨Y, hY, hiff⟩ ↦ ⟨Y, hY, ?_⟩, fun ⟨Y, hY, hEq⟩ ↦ ⟨Y, hY, ?_⟩⟩
  · ext A; simpa [ℱ', starSubspaceSet_def] using hiff A
  · intro A; simp [ℱ', hEq, mem_starSubspaceSet_iff]
  · ext A; simpa [ℱ', hyperplaneSubspaceSet_def] using hiff A
  · intro A; simp [ℱ', hEq, mem_hyperplaneSubspaceSet_iff]

end MiddleClassification

/-! ### 4. Unified `2k ≤ dim_F V` classification, sub-middle `2k - 1` regime, and witnesses -/

section UnifiedAndLowDim

/-- **Unified Hsieh Equality Classification (`2k ≤ dim_F V`, `Finset` form)**: for $1 \le k$ and
$2k \le \dim_F V$ over any finite division ring $F$, a $k$-uniform intersecting family
`ℱ : Finset (Submodule F V)` attains `#ℱ = qBinom (Nat.card F) (dim_F V - 1) (k - 1)` if and only
if either $\mathcal{F}$ is the full star of $k$-subspaces containing a line $L$ ($\dim_F L = 1$),
or $\dim_F V = 2k$ and $\mathcal{F}$ is the full hyperplane co-star of $k$-subspaces contained in a
hyperplane $Y$ ($\dim_F Y = 2k - 1$). -/
theorem card_eq_qBinom_pred_iff_of_two_mul_le {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k ≤ Module.finrank F V) {ℱ : Finset (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k)
    (hint : IsIntersectingFamily (ℱ : Set (Submodule F V))) :
    #ℱ = qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) ↔
      (∃ L : Submodule F V, Module.finrank F L = 1 ∧
        ∀ A, A ∈ ℱ ↔ L ≤ A ∧ Module.finrank F A = k) ∨
      (Module.finrank F V = 2 * k ∧
        ∃ Y : Submodule F V, Module.finrank F Y = 2 * k - 1 ∧
          ∀ A, A ∈ ℱ ↔ A ≤ Y ∧ Module.finrank F A = k) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  rcases lt_or_eq_of_le h2k with hlt | heq
  · rw [Nat.card_eq_fintype_card, card_eq_qBinom_pred_iff_exists_line hk hlt hsz hint]
    refine ⟨fun ⟨L, hL, hEq⟩ ↦ Or.inl ⟨L, hL, fun A ↦ by simp [hEq]⟩, fun h ↦ ?_⟩
    rcases h with ⟨L, hL, hiff⟩ | ⟨hdim, -⟩
    · refine ⟨L, hL, ?_⟩
      ext A; simp [hiff A]
    · omega
  · have hdim : Module.finrank F V = 2 * k := heq.symm
    rw [show Module.finrank F V - 1 = 2 * k - 1 by omega,
      card_eq_qBinom_middle_iff hk hdim hsz hint]
    exact or_congr Iff.rfl ⟨fun h ↦ ⟨hdim, h⟩, fun h ↦ h.2⟩

/-- **Unified Hsieh Equality Classification (`2k ≤ dim_F V`, `Set` / `Nat.card` form)**: for
$1 \le k$ and $2k \le \dim_F V$ over any finite division ring $F$, a $k$-uniform intersecting
family `ℱ : Set (Submodule F V)` attains `Nat.card ℱ = qBinom (Nat.card F) (dim_F V - 1) (k - 1)`
if and only if `ℱ = starSubspaceSet L k` ($\dim_F L = 1$) or $\dim_F V = 2k$ and
`ℱ = hyperplaneSubspaceSet Y k` ($\dim_F Y = 2k - 1$). -/
theorem natCard_eq_qBinom_pred_iff_of_two_mul_le {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k ≤ Module.finrank F V) {ℱ : Set (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k) (hint : IsIntersectingFamily ℱ) :
    Nat.card ℱ = qBinom (Nat.card F) (Module.finrank F V - 1) (k - 1) ↔
      (∃ L : Submodule F V, Module.finrank F L = 1 ∧ ℱ = starSubspaceSet L k) ∨
      (Module.finrank F V = 2 * k ∧
        ∃ Y : Submodule F V, Module.finrank F Y = 2 * k - 1 ∧ ℱ = hyperplaneSubspaceSet Y k) := by
  rcases lt_or_eq_of_le h2k with hlt | heq
  · rw [natCard_eq_qBinom_pred_iff_exists_starSubspaceSet hk hlt hsz hint]
    refine ⟨Or.inl, fun h ↦ ?_⟩
    rcases h with hL | ⟨hdim, -⟩
    · exact hL
    · omega
  · have hdim : Module.finrank F V = 2 * k := heq.symm
    rw [show Module.finrank F V - 1 = 2 * k - 1 by omega,
      natCard_eq_qBinom_middle_iff hk hdim hsz hint]
    exact or_congr Iff.rfl ⟨fun h ↦ ⟨hdim, h⟩, fun h ↦ h.2⟩

/-- **Sub-Middle Automatic Intersection**: over any division ring $F$ and finite-dimensional space
$V$ with $\dim_F V < 2k$, every $k$-uniform family $\mathcal{F}$ of subspaces is automatically
intersecting. -/
theorem isIntersectingFamily_of_finrank_lt_two_mul {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ}
    (hlt : Module.finrank F V < 2 * k) {ℱ : Set (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k) :
    IsIntersectingFamily ℱ := by
  rw [isIntersectingFamily_iff]
  intro A hA B hB hbot
  have hmod := finrank_sup_add_finrank_inf_eq A B
  have hle : Module.finrank F ↥(A ⊔ B) ≤ Module.finrank F V := Submodule.finrank_le (A ⊔ B)
  rw [hsz hA, hsz hB, hbot, finrank_bot, add_zero] at hmod
  omega

/-- **Sub-Middle Upper Bound (`dim_F V = 2k - 1`)**: when $\dim_F V = 2k - 1$ over a finite
division ring $F$, every $k$-uniform family `ℱ : Finset (Submodule F V)` (which is automatically
intersecting when $k \ge 1$) has cardinality at most $\binom{2k - 1}{k}_{|F|}$. -/
theorem card_le_qBinom_of_finrank_eq_two_mul_sub_one {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ}
    (hdim : Module.finrank F V = 2 * k - 1) {ℱ : Finset (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k) :
    #ℱ ≤ qBinom (Nat.card F) (2 * k - 1) k := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card, ← hdim, ← card_finrank_eq (F := F) (V := V) k]
  exact Finset.card_le_card fun A hA ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsz hA⟩

/-- **Sub-Middle Equality Classification (`dim_F V = 2k - 1`)**: when $\dim_F V = 2k - 1$ over a
finite division ring $F$, a $k$-uniform family `ℱ : Finset (Submodule F V)` attains
$\binom{2k - 1}{k}_{|F|}$ if and only if $\mathcal{F}$ is the entire Grassmannian of $k$-subspaces
of $V$. -/
theorem card_eq_qBinom_iff_of_finrank_eq_two_mul_sub_one {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ}
    (hdim : Module.finrank F V = 2 * k - 1) {ℱ : Finset (Submodule F V)}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k) :
    #ℱ = qBinom (Nat.card F) (2 * k - 1) k ↔
      ∀ A : Submodule F V, A ∈ ℱ ↔ Module.finrank F A = k := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card, ← hdim, ← card_finrank_eq (F := F) (V := V) k]
  refine ⟨fun hcard A ↦ ⟨fun hA ↦ hsz hA, fun hAk ↦ ?_⟩, fun hiff ↦ ?_⟩
  · have heq := Finset.eq_of_subset_of_card_le
      (fun B hB ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsz hB⟩) hcard.ge
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAk⟩
  · congr 1
    ext A
    simp [hiff A]

end UnifiedAndLowDim

/-! ### 5. Concrete `[Nontrivial]` middle-dimension and sub-middle witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` middle-dimension classification witness on $2$-planes in
$\mathbb{F}_2^4$ ($q = 2, n = 4, k = 2$):
1. Every $2$-uniform intersecting family of maximum size $\binom{3}{1}_2 = 7$ is either a star on a
   line $L$ ($\dim L = 1$) or a hyperplane co-star in a $3$-space $Y$ ($\dim Y = 3$).
2. A star family of size $7$ is not contained in any $3$-space, and a hyperplane co-star of size
   $7$ contains no common line, certifying that both branches are genuinely realized and
   distinct. -/
theorem exists_middle_rigidity_witness_zmod_two_fin_four :
    Nontrivial (Fin 4 → ZMod 2) ∧
      (∀ ℱ : Finset (Submodule (ZMod 2) (Fin 4 → ZMod 2)),
        (∀ A ∈ ℱ, Module.finrank (ZMod 2) A = 2) →
        IsIntersectingFamily (ℱ : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))) →
        #ℱ = 7 →
        (∃ L : Submodule (ZMod 2) (Fin 4 → ZMod 2), Module.finrank (ZMod 2) L = 1 ∧
          ∀ A, A ∈ ℱ ↔ L ≤ A ∧ Module.finrank (ZMod 2) A = 2) ∨
        (∃ Y : Submodule (ZMod 2) (Fin 4 → ZMod 2), Module.finrank (ZMod 2) Y = 3 ∧
          ∀ A, A ∈ ℱ ↔ A ≤ Y ∧ Module.finrank (ZMod 2) A = 2)) ∧
      (∃ 𝒮 : Finset (Submodule (ZMod 2) (Fin 4 → ZMod 2)),
        (∀ A ∈ 𝒮, Module.finrank (ZMod 2) A = 2) ∧
        IsIntersectingFamily (𝒮 : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))) ∧
        #𝒮 = 7 ∧
        IsStarSubspaceFamily (𝒮 : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))) ∧
        ¬ ∃ Y : Submodule (ZMod 2) (Fin 4 → ZMod 2), Module.finrank (ZMod 2) Y = 3 ∧
          ∀ A ∈ 𝒮, A ≤ Y) ∧
      (∃ ℋ : Finset (Submodule (ZMod 2) (Fin 4 → ZMod 2)),
        (∀ A ∈ ℋ, Module.finrank (ZMod 2) A = 2) ∧
        IsIntersectingFamily (ℋ : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))) ∧
        #ℋ = 7 ∧
        ¬ IsStarSubspaceFamily (ℋ : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)))) := by
  classical
  have hfin4 : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 :=
    Module.finrank_fin_fun (ZMod 2)
  obtain ⟨-, ⟨𝒮, h𝒮_sz, h𝒮_star, h𝒮_card⟩, ⟨ℋ, hℋ_sz, hℋ_int, hℋ_nstar, hℋ_card⟩, -⟩ :=
    exists_hyperplane_extremal_non_star_zmod_two_fin_four
  refine ⟨inferInstance, fun ℱ hsz hint hcard7 ↦ ?_,
    ⟨𝒮, h𝒮_sz, h𝒮_star.isIntersectingFamily, h𝒮_card, h𝒮_star, ?_⟩,
    ⟨ℋ, hℋ_sz, hℋ_int, hℋ_card, hℋ_nstar⟩⟩
  · refine (card_eq_qBinom_middle_iff (k := 2) (by decide) hfin4 hsz hint).mp ?_
    rw [Nat.card_zmod, show 2 * 2 - 1 = 3 from rfl, show 2 - 1 = 1 from rfl,
      qBinom_two_three_one, hcard7]
  · rintro ⟨Y, hY, h𝒮Y⟩
    obtain ⟨L, hL, hL𝒮⟩ := isStarSubspaceFamily_iff.mp h𝒮_star
    obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp (by omega : 0 < #𝒮)
    have hLY : L ≤ Y := (hL𝒮 hA₀).trans (h𝒮Y A₀ hA₀)
    have hsub : 𝒮 ⊆ Finset.univ.filter
        (fun A : Submodule (ZMod 2) (Fin 4 → ZMod 2) ↦
          L ≤ A ∧ A ≤ Y ∧ Module.finrank (ZMod 2) A = Module.finrank (ZMod 2) L + 1) :=
      fun A hA ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL𝒮 hA, h𝒮Y A hA,
        by rw [hL, h𝒮_sz A hA]⟩
    have hle := Finset.card_le_card hsub
    have hq21 : qBinom 2 2 1 = 3 := by decide
    rw [card_le_and_le_and_finrank_eq hLY 1, hY, hL, ZMod.card 2, show 3 - 1 = 2 from rfl,
      hq21, h𝒮_card] at hle
    omega

/-- Concrete `[Nontrivial]` sub-middle (`dim_F V = 2k - 1`) witness on $2$-planes in
$\mathbb{F}_2^3$ ($q = 2, n = 3 = 2 \cdot 2 - 1, k = 2$): the full Grassmannian of all $7$ planes
is the unique extremal $2$-uniform intersecting family of size $\binom{3}{2}_2 = 7$, and is not a
star subspace family. -/
theorem exists_two_mul_sub_one_witness_zmod_two_fin_three :
    Nontrivial (Fin 3 → ZMod 2) ∧
      ∃ 𝒰 : Finset (Submodule (ZMod 2) (Fin 3 → ZMod 2)),
        (∀ A ∈ 𝒰, Module.finrank (ZMod 2) A = 2) ∧
        IsIntersectingFamily (𝒰 : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) ∧
        #𝒰 = 7 ∧
        ¬ IsStarSubspaceFamily (𝒰 : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) := by
  classical
  have hfin3 : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun (ZMod 2)
  let 𝒰 := Finset.univ.filter
    (fun A : Submodule (ZMod 2) (Fin 3 → ZMod 2) ↦ Module.finrank (ZMod 2) A = 2)
  have hsz : ∀ ⦃A⦄, A ∈ 𝒰 → Module.finrank (ZMod 2) A = 2 :=
    fun _ hA ↦ (Finset.mem_filter.mp hA).2
  have hcard7 : #𝒰 = 7 := by
    rw [(card_eq_qBinom_iff_of_finrank_eq_two_mul_sub_one (k := 2) hfin3 hsz).mpr
      (fun A ↦ by simp [𝒰]), Nat.card_zmod]
    exact (qBinom_symm (2 : ℕ) (by decide : 1 ≤ 3)).trans qBinom_two_three_one
  have hcoe : (𝒰 : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) =
      hyperplaneSubspaceSet (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) 2 := by
    ext A; simp [𝒰, hyperplaneSubspaceSet_def]
  exact ⟨inferInstance, 𝒰, hsz,
    isIntersectingFamily_of_finrank_lt_two_mul (k := 2) (by omega)
      (fun _ hA ↦ hsz (Finset.mem_coe.mp hA)),
    hcard7,
    hcoe ▸ not_isStarSubspaceFamily_hyperplaneSubspaceSet (k := 2) (by decide)
      (by rw [finrank_top, hfin3])⟩

end Witnesses

end Submodule
end
