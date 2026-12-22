module

public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import Mathlib.Analysis.Subadditive

/-!
# Word Translation Length and Distorted Elements in Groups

This module develops Gromov's asymptotic word translation length $\tau_S(g)$ and element distortion
in groups on top of `Group.wordLength`: Fekete convergence, integer-power homogeneity, conjugation
invariance, logarithmic vanishing criteria (with the outside-closure subadditivity counterexample),
homomorphism and generator-change bounds, finitely generated subgroup characterizations, closure
laws, the real-character obstruction on `Multiplicative ℤ`, and `Group.dyadicTransPerm`.

## Main declarations

* **Word translation length**: `Group.wordTranslationLength`, `Group.wordTranslationLength_def`,
  nonnegativity, division/word-length/identity/inversion/finite-order lemmas,
  `Group.subadditive_wordLength_pow` and `Group.not_subadditive_wordLength_pow_two_zpowers`,
  `Group.tendsto_wordTranslationLength`, `Group.mul_wordTranslationLength_le_wordLength_pow`,
  `Group.mul_wordTranslationLength_le_wordLength_zpow`, `Group.wordTranslationLength_pow`,
  `Group.wordTranslationLength_zpow`, `Group.wordTranslationLength_conj`,
  `Group.wordTranslationLength_eq_zero_iff_exists_strictMono_tendsto`, and
  `Group.wordTranslationLength_eq_zero_of_zpow_mul_le_log`.
* **Homomorphism & generator-change bounds**: `Group.wordLength_map_le`,
  `Group.wordTranslationLength_map_le`, `Group.wordLength_image_subtypeVal`,
  `Group.wordTranslationLength_image_subtypeVal`,
  `Group.exists_wordLength_le_mul_of_subset_closure`,
  `Group.exists_wordTranslationLength_le_mul_of_subset_closure`, and
  `Group.wordTranslationLength_eq_zero_iff_of_closure_eq`.
* **Element distortion & witnesses**: `Group.IsDistortedElement`, `Group.IsDistortedIn`,
  `Group.IsInfiniteOrderDistorted`, `Group.isDistortedElement_iff_exists_fg_subgroup`,
  `Group.isDistortedIn_iff_exists_finite_subset`, `Group.isDistortedIn_top_iff`, closure laws
  (`one`, `of_isOfFinOrder`, `inv`, `zpow`, `conj`, `map`, `map_injective`, `mono`),
  logarithmic criteria (`isDistorted*_of_zpow_mul_le_log`), real-character obstruction
  (`wordTranslationLength_pos_of_hom_multiplicative_real`,
  `not_isDistortedElement_of_hom_multiplicative_real`, `isDistortedElement_multiplicative_int_iff`,
  `not_isInfiniteOrderDistorted_multiplicative_int`), and the dyadic affine witness
  (`dyadicTransPerm`, `dyadicDoublePerm`, `dyadicDoublePerm_pow_conj_dyadicTransPerm`,
  `not_isOfFinOrder_dyadicTransPerm`, `isDistortedElement_dyadicTransPerm`,
  `isInfiniteOrderDistorted_dyadicTransPerm`, `not_isDistortedIn_zpowers_dyadicTransPerm`).

## References

* Juliusz Banecki, Tomasz Szarek, *Distortion in the group of circle homeomorphisms*,
  arXiv:2104.11973 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Topology

namespace Group

section WordTranslationLength
variable {G : Type*} [Group G]

private lemma wordLength_eq_zero_of_notMem_closure {S : Set G} {g : G}
    (hg : g ∉ Subgroup.closure S) : wordLength S g = 0 := by
  rw [wordLength_def]; apply Monoid.setWordLength_eq_zero_of_notMem_closure
  rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure]

/-- Asymptotic word translation length $\tau_S(g) = \inf_{n \ge 1} |g^n|_S / n \in [0, \infty)$. -/
noncomputable def wordTranslationLength (S : Set G) (g : G) : ℝ :=
  sInf ((fun n : ℕ ↦ (wordLength S (g ^ n) : ℝ) / (n : ℝ)) '' Set.Ici 1)

/-- Definitional unfolding of `Group.wordTranslationLength`. -/
lemma wordTranslationLength_def (S : Set G) (g : G) : wordTranslationLength S g =
    sInf ((fun n : ℕ ↦ (wordLength S (g ^ n) : ℝ) / (n : ℝ)) '' Set.Ici 1) := rfl

/-- Nonnegativity of `Group.wordTranslationLength`. -/
lemma wordTranslationLength_nonneg (S : Set G) (g : G) :
    0 ≤ wordTranslationLength S g :=
  Real.sInf_nonneg (by rintro _ ⟨n, _, rfl⟩; positivity)

/-- Upper bound $\tau_S(g) \le |g^n|_S / n$ for any positive exponent $n > 0$. -/
lemma wordTranslationLength_le_div (S : Set G) (g : G) {n : ℕ} (hn : 0 < n) :
    wordTranslationLength S g ≤ (wordLength S (g ^ n) : ℝ) / (n : ℝ) :=
  csInf_le ⟨0, by rintro _ ⟨k, _, rfl⟩; positivity⟩ ⟨n, hn, rfl⟩

/-- Upper bound $\tau_S(g) \le |g|_S$ by the single-step word length. -/
lemma wordTranslationLength_le_wordLength (S : Set G) (g : G) :
    wordTranslationLength S g ≤ (wordLength S g : ℝ) := by
  simpa using wordTranslationLength_le_div S g zero_lt_one

/-- Vanishing of `Group.wordTranslationLength` at $1 \in G$. -/
@[simp, grind =] lemma wordTranslationLength_one (S : Set G) :
    wordTranslationLength S (1 : G) = 0 :=
  le_antisymm ((wordTranslationLength_le_wordLength S 1).trans (by simp))
    (wordTranslationLength_nonneg S 1)

/-- Inversion invariance of `Group.wordTranslationLength`: $\tau_S(g^{-1}) = \tau_S(g)$. -/
@[simp, grind =] theorem wordTranslationLength_inv (S : Set G) (g : G) :
    wordTranslationLength S g⁻¹ = wordTranslationLength S g := by
  rw [wordTranslationLength_def, wordTranslationLength_def]; congr 1; ext x; simp [inv_pow]

/-- Every finite-order element $g \in G$ has $\tau_S(g) = 0$ relative to any $S \subseteq G$. -/
theorem wordTranslationLength_eq_zero_of_isOfFinOrder {S : Set G} {g : G}
    (hg : IsOfFinOrder g) : wordTranslationLength S g = 0 := by
  obtain ⟨n, hn, hgn⟩ := hg.exists_pow_eq_one
  exact le_antisymm (by simpa [hgn] using wordTranslationLength_le_div S g hn)
    (wordTranslationLength_nonneg S g)

/-- Subadditivity of $n \mapsto |g^n|_S$ whenever $g \in \langle S \rangle$. -/
theorem subadditive_wordLength_pow {S : Set G} {g : G}
    (hg : g ∈ Subgroup.closure S) :
    Subadditive (fun n : ℕ ↦ (wordLength S (g ^ n) : ℝ)) := fun m n ↦ by
  simp only [pow_add]
  exact_mod_cast wordLength_mul_le_of_mem_closure (Subgroup.pow_mem _ hg m)
    (Subgroup.pow_mem _ hg n)

/-- Sharp guard counterexample: outside $\langle S \rangle$, the totalized default $|g|_S = 0$
breaks subadditivity of $n \mapsto |g^n|_S$, here for $S = \{2\}$ and $g = 1$ in
`Multiplicative ℤ`. -/
theorem not_subadditive_wordLength_pow_two_zpowers :
    ¬ Subadditive (fun n : ℕ ↦
      (wordLength ({Multiplicative.ofAdd (2 : ℤ)} : Set (Multiplicative ℤ))
        ((Multiplicative.ofAdd (1 : ℤ)) ^ n) : ℝ)) := fun hsub ↦ by
  set S : Set (Multiplicative ℤ) := {Multiplicative.ofAdd (2 : ℤ)}
  set g : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  have hg_notMem : g ∉ Subgroup.closure S := fun hg ↦ by
    have hdvd : ∀ x ∈ Subgroup.closure S, (2 : ℤ) ∣ Multiplicative.toAdd x := fun x hx ↦ by
      induction hx using Subgroup.closure_induction with
      | mem _ hy => obtain rfl := Set.mem_singleton_iff.mp hy; exact ⟨1, by simp⟩
      | one => simp
      | mul _ _ _ _ ih₁ ih₂ => simpa [toAdd_mul] using dvd_add ih₁ ih₂
      | inv _ _ ih => simpa [toAdd_inv] using dvd_neg.mpr ih
    obtain ⟨k, hk⟩ := hdvd g hg
    have h1 : (1 : ℤ) = 2 * k := by simpa [g] using hk
    omega
  have hw1 : wordLength S (g ^ 1) = 0 := pow_one g ▸ wordLength_eq_zero_of_notMem_closure hg_notMem
  have hw2 : wordLength S (g ^ 2) ≠ 0 := fun h0 ↦ by
    have h :=
      (wordLength_eq_zero_iff (Subgroup.subset_closure (by simp [S, g, ← ofAdd_nsmul]))).mp h0
    simp [g, ← ofAdd_nsmul] at h
  have h11 := hsub 1 1; simp only [hw1, Nat.cast_zero, add_zero] at h11
  linarith [(mod_cast Nat.pos_of_ne_zero hw2 : (1 : ℝ) ≤ wordLength S (g ^ (1 + 1)))]

private lemma wordTranslationLength_eq_lim {S : Set G} {g : G}
    (hg : g ∈ Subgroup.closure S) :
    wordTranslationLength S g = (subadditive_wordLength_pow hg).lim := by
  rw [Subadditive.lim, wordTranslationLength_def]

/-- Fekete convergence $\lim_{n \to \infty} |g^n|_S / n = \tau_S(g)$ for $g \in \langle S
\rangle$. -/
theorem tendsto_wordTranslationLength {S : Set G} {g : G}
    (hg : g ∈ Subgroup.closure S) :
    Filter.Tendsto (fun n : ℕ ↦ (wordLength S (g ^ n) : ℝ) / (n : ℝ)) Filter.atTop
      (𝓝 (wordTranslationLength S g)) := by
  rw [wordTranslationLength_eq_lim hg]
  exact (subadditive_wordLength_pow hg).tendsto_lim ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩

/-- Lower bound $n \tau_S(g) \le |g^n|_S$ for $n \in \mathbb{N}$ when $g \in \langle S \rangle$. -/
theorem mul_wordTranslationLength_le_wordLength_pow {S : Set G} {g : G}
    (hg : g ∈ Subgroup.closure S) (n : ℕ) :
    (n : ℝ) * wordTranslationLength S g ≤ (wordLength S (g ^ n) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hle := (subadditive_wordLength_pow hg).lim_le_div
      ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩ hn.ne'
    rw [← wordTranslationLength_eq_lim hg, le_div_iff₀ (Nat.cast_pos.mpr hn)] at hle
    linarith

/-- Lower bound $|k| \tau_S(g) \le |g^k|_S$ for $k \in \mathbb{Z}$ ($g \in \langle S \rangle$). -/
theorem mul_wordTranslationLength_le_wordLength_zpow {S : Set G} {g : G}
    (hg : g ∈ Subgroup.closure S) (k : ℤ) :
    |(k : ℝ)| * wordTranslationLength S g ≤ (wordLength S (g ^ k) : ℝ) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using mul_wordTranslationLength_le_wordLength_pow hg n
  · simpa [zpow_neg, zpow_natCast, wordLength_inv] using
      mul_wordTranslationLength_le_wordLength_pow hg n

/-- Positive homogeneity $\tau_S(g^k) = k \tau_S(g)$ for $k \in \mathbb{N}$ when $g \in \langle S
\rangle$. -/
theorem wordTranslationLength_pow {S : Set G} {g : G}
    (hg : g ∈ Subgroup.closure S) (k : ℕ) :
    wordTranslationLength S (g ^ k) = (k : ℝ) * wordTranslationLength S g := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine tendsto_nhds_unique (tendsto_wordTranslationLength (Subgroup.pow_mem _ hg k))
      ((tendsto_const_nhds.mul ((tendsto_wordTranslationLength hg).comp
        (Filter.tendsto_id.atTop_mul_const' hk))).congr' ?_)
    filter_upwards [Filter.eventually_ne_atTop 0] with n _
    simp only [Function.comp_apply, id_eq, pow_mul', Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr hk.ne']

/-- Homogeneity $\tau_S(g^k) = |k| \tau_S(g)$ for $k \in \mathbb{Z}$ when $g \in \langle S
\rangle$. -/
theorem wordTranslationLength_zpow {S : Set G} {g : G}
    (hg : g ∈ Subgroup.closure S) (k : ℤ) :
    wordTranslationLength S (g ^ k) = |(k : ℝ)| * wordTranslationLength S g := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using wordTranslationLength_pow hg n
  · simpa [zpow_neg, zpow_natCast, wordTranslationLength_inv] using
      wordTranslationLength_pow hg n

private lemma wordTranslationLength_conj_le {S : Set G} {g h : G}
    (hg : g ∈ Subgroup.closure S) (hh : h ∈ Subgroup.closure S) :
    wordTranslationLength S (h * g * h⁻¹) ≤ wordTranslationLength S g := by
  have hconj := Subgroup.mul_mem _ (Subgroup.mul_mem _ hh hg) (Subgroup.inv_mem _ hh)
  have hlim : Filter.Tendsto (fun n : ℕ ↦
      ((2 * wordLength S h : ℕ) : ℝ) / n + (wordLength S (g ^ n) : ℝ) / n)
      Filter.atTop (𝓝 (wordTranslationLength S g)) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
      (tendsto_wordTranslationLength hg)
  refine le_of_tendsto_of_tendsto (tendsto_wordTranslationLength hconj) hlim ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  rw [← add_div, conj_pow]
  have h1 := wordLength_mul_le_of_mem_closure (Subgroup.mul_mem _ hh (Subgroup.pow_mem _ hg n))
    (Subgroup.inv_mem _ hh)
  have h2 := wordLength_mul_le_of_mem_closure hh (Subgroup.pow_mem _ hg n)
  rw [wordLength_inv] at h1
  exact div_le_div_of_nonneg_right (mod_cast h1.trans (by omega)) (Nat.cast_nonneg n)

/-- Conjugation invariance $\tau_S(h g h^{-1}) = \tau_S(g)$ when $g, h \in \langle S \rangle$. -/
theorem wordTranslationLength_conj {S : Set G} {g h : G}
    (hg : g ∈ Subgroup.closure S) (hh : h ∈ Subgroup.closure S) :
    wordTranslationLength S (h * g * h⁻¹) = wordTranslationLength S g := by
  refine le_antisymm (wordTranslationLength_conj_le hg hh) ?_
  have hconj := Subgroup.mul_mem _ (Subgroup.mul_mem _ hh hg) (Subgroup.inv_mem _ hh)
  simpa [mul_assoc] using wordTranslationLength_conj_le hconj (Subgroup.inv_mem _ hh)

/-- Subsequence characterization of $\tau_S(g) = 0$ for $g \in \langle S \rangle$. -/
theorem wordTranslationLength_eq_zero_iff_exists_strictMono_tendsto {S : Set G}
    {g : G} (hg : g ∈ Subgroup.closure S) :
    wordTranslationLength S g = 0 ↔
      ∃ u : ℕ → ℕ, StrictMono u ∧
        Filter.Tendsto (fun i ↦ (wordLength S (g ^ u i) : ℝ) / (u i : ℝ)) Filter.atTop (𝓝 0) :=
  ⟨fun h0 ↦ ⟨id, strictMono_id, h0 ▸ tendsto_wordTranslationLength hg⟩,
    fun ⟨_, hu, ht⟩ ↦ tendsto_nhds_unique ((tendsto_wordTranslationLength hg).comp
      hu.tendsto_atTop) ht⟩

/-- Logarithmic subsequence vanishing criterion: if $g \in \langle S \rangle$, $m \ne 0$, $u$ is
strictly increasing, and $|g^{m u_i}|_S \le C \log u_i$ eventually, then $\tau_S(g) = 0$. -/
theorem wordTranslationLength_eq_zero_of_zpow_mul_le_log {S : Set G} {g : G}
    (hg : g ∈ Subgroup.closure S) {m : ℤ} (hm : m ≠ 0) {u : ℕ → ℕ} (hu : StrictMono u)
    {C : ℝ} (hbound : ∀ᶠ i in Filter.atTop,
      (wordLength S (g ^ (m * (u i : ℤ))) : ℝ) ≤ C * Real.log (u i : ℝ)) :
    wordTranslationLength S g = 0 := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlog : Filter.Tendsto (fun i : ℕ ↦ C * (Real.log (u i : ℝ) / u i)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds (x := C)).mul
      (h1.comp (tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop))
  have htend : Filter.Tendsto
      (fun i : ℕ ↦ (wordLength S ((g ^ m) ^ u i) : ℝ) / u i) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [hbound, Filter.eventually_ge_atTop 1] with i hi hi1
    rw [← zpow_natCast, ← zpow_mul, mul_div_assoc']
    exact div_le_div_of_nonneg_right hi
      (Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (hu hi1))).le
  have hgm := (wordTranslationLength_eq_zero_iff_exists_strictMono_tendsto
    (Subgroup.zpow_mem _ hg m)).mpr ⟨u, hu, htend⟩
  rw [wordTranslationLength_zpow hg m] at hgm
  exact (mul_eq_zero.mp hgm).resolve_left (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hm))

end WordTranslationLength

section HomAndSubgroupBounds

/-- Monotonicity of `Group.wordLength` under $\varphi : G \to H$ when $g \in \langle S \rangle$. -/
theorem wordLength_map_le {G H : Type*} [Group G] [Group H] (φ : G →* H)
    {S : Set G} {g : G} (hg : g ∈ Subgroup.closure S) :
    wordLength (φ '' S) (φ g) ≤ wordLength S g := by
  have hg' : g ∈ Submonoid.closure (symmUnit S) := by
    rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure]
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hg'
  have hw_map : Monoid.IsWordOver (symmUnit (φ '' S)) (w.map φ) (φ g) :=
    ⟨fun b hb ↦ by
      rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
      rcases mem_symmUnit_iff.mp (hw.1 a ha) with haS | hainv | rfl
      · exact mem_symmUnit_iff.mpr (Or.inl ⟨a, haS, rfl⟩)
      · exact mem_symmUnit_iff.mpr (Or.inr (Or.inl ⟨a⁻¹, hainv, map_inv φ a⟩))
      · rw [map_one]; exact one_mem_symmUnit _,
    by rw [← hw.2]; exact (map_list_prod φ w).symm⟩
  exact (Monoid.setWordLength_le_length hw_map).trans_eq (by simp [hlen, wordLength_def])

/-- Monotonicity of `Group.wordTranslationLength` under $\varphi : G \to H$ for $g \in \langle S
\rangle$. -/
theorem wordTranslationLength_map_le {G H : Type*} [Group G] [Group H]
    (φ : G →* H) {S : Set G} {g : G} (hg : g ∈ Subgroup.closure S) :
    wordTranslationLength (φ '' S) (φ g) ≤ wordTranslationLength S g := by
  have hφg : φ g ∈ Subgroup.closure (φ '' S) := by
    rw [← MonoidHom.map_closure]; exact Subgroup.mem_map_of_mem φ hg
  refine le_of_tendsto_of_tendsto (tendsto_wordTranslationLength hφg)
    (tendsto_wordTranslationLength hg) ?_
  filter_upwards with n; rw [← map_pow]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (wordLength_map_le φ (Subgroup.pow_mem _ hg n))) (Nat.cast_nonneg n)

/-- Unconditional equality of group word lengths under subgroup coercion `Subtype.val : H → G`. -/
theorem wordLength_image_subtypeVal {G : Type*} [Group G] (H : Subgroup G)
    (S : Set H) (x : H) :
    wordLength ((Subtype.val : H → G) '' S) (x : G) = wordLength S x := by
  by_cases hx : x ∈ Subgroup.closure S
  · refine le_antisymm (wordLength_map_le H.subtype hx) ?_
    have hxG : (x : G) ∈ Submonoid.closure (symmUnit ((Subtype.val : H → G) '' S)) := by
      rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure, SetLike.mem_coe]
      change H.subtype x ∈ Subgroup.closure (H.subtype '' S)
      rw [← MonoidHom.map_closure]; exact Subgroup.mem_map_of_mem H.subtype hx
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hxG
    have hlift : ∀ l : List G, (∀ a ∈ l, a ∈ symmUnit ((Subtype.val : H → G) '' S)) →
        ∃ u : List H, (∀ b ∈ u, b ∈ symmUnit S) ∧ u.map Subtype.val = l := fun l ↦ by
      induction l with
      | nil => exact fun _ ↦ ⟨[], fun _ h ↦ (List.not_mem_nil h).elim, rfl⟩
      | cons a t ih =>
        intro hl; obtain ⟨u, hu, hut⟩ := ih fun z hz ↦ hl z (List.mem_cons_of_mem a hz)
        rcases mem_symmUnit_iff.mp (hl a List.mem_cons_self) with ⟨s, hs, rfl⟩ |
            ⟨s, hs, hinv⟩ | rfl
        · exact ⟨s :: u, fun b hb ↦ (List.mem_cons.mp hb).elim (· ▸ subset_symmUnit S hs) (hu b),
            by simp [hut]⟩
        · exact ⟨s⁻¹ :: u, fun b hb ↦ (List.mem_cons.mp hb).elim
            (· ▸ inv_mem_symmUnit_of_mem (subset_symmUnit S hs)) (hu b),
            by simp [hut, show (s⁻¹ : H).val = a by simp [hinv]]⟩
        · exact ⟨1 :: u, fun b hb ↦ (List.mem_cons.mp hb).elim (· ▸ one_mem_symmUnit S) (hu b),
            by simp [hut]⟩
    obtain ⟨u, hu, hu_map⟩ := hlift w hw.1
    have hlen_u : u.length = w.length := by simpa using congrArg List.length hu_map
    exact (Monoid.setWordLength_le_length ⟨hu, Subtype.val_injective (by
      simpa [← hu_map] using hw.2)⟩).trans_eq (by simp [hlen_u, hlen, wordLength_def])
  · have hxG : (x : G) ∉ Subgroup.closure ((Subtype.val : H → G) '' S) := fun hm ↦ by
      change (x : G) ∈ Subgroup.closure (H.subtype '' S) at hm
      rw [← MonoidHom.map_closure, Subgroup.mem_map] at hm
      obtain ⟨y, hy, hyx⟩ := hm; exact hx (Subtype.val_injective hyx ▸ hy)
    rw [wordLength_eq_zero_of_notMem_closure hxG, wordLength_eq_zero_of_notMem_closure hx]

/-- Unconditional equality of word translation lengths under `Subtype.val : H → G`. -/
theorem wordTranslationLength_image_subtypeVal {G : Type*} [Group G]
    (H : Subgroup G) (S : Set H) (x : H) :
    wordTranslationLength ((Subtype.val : H → G) '' S) (x : G) = wordTranslationLength S x := by
  rw [wordTranslationLength_def, wordTranslationLength_def]; congr 1; ext r
  simp only [Set.mem_image, Set.mem_Ici]
  constructor <;> rintro ⟨n, hn, rfl⟩ <;> refine ⟨n, hn, ?_⟩ <;>
    rw [← Subgroup.coe_pow, wordLength_image_subtypeVal]

/-- If $S_1$ is finite and $S_1 \subseteq \langle S_2 \rangle$, there exists $K > 0$ in
$\mathbb{N}$ such that $|g|_{S_2} \le K |g|_{S_1}$ for all $g \in \langle S_1 \rangle$. -/
theorem exists_wordLength_le_mul_of_subset_closure {G : Type*} [Group G]
    {S₁ S₂ : Set G} (hFin : S₁.Finite) (hSub : S₁ ⊆ Subgroup.closure S₂) :
    ∃ K : ℕ, 0 < K ∧ ∀ g ∈ Subgroup.closure S₁, wordLength S₂ g ≤ K * wordLength S₁ g := by
  classical
  let K : ℕ := max (hFin.toFinset.sup (wordLength S₂)) 1
  have ha : ∀ a ∈ symmUnit S₁, a ∈ Subgroup.closure S₂ ∧ wordLength S₂ a ≤ K := fun a ha ↦ by
    have hs : ∀ x ∈ S₁, wordLength S₂ x ≤ K := fun x hx ↦
      (Finset.le_sup (f := wordLength S₂) (hFin.mem_toFinset.mpr hx)).trans (le_max_left _ _)
    rcases mem_symmUnit_iff.mp ha with h1 | hi | rfl
    · exact ⟨hSub h1, hs a h1⟩
    · exact ⟨inv_inv a ▸ Subgroup.inv_mem _ (hSub hi), wordLength_inv S₂ a ▸ hs a⁻¹ hi⟩
    · exact ⟨Subgroup.one_mem _, by simp⟩
  have hword : ∀ w : List G, (∀ a ∈ w, a ∈ symmUnit S₁) →
      w.prod ∈ Subgroup.closure S₂ ∧ wordLength S₂ w.prod ≤ K * w.length := fun w ↦ by
    induction w with
    | nil => exact fun _ ↦ by simp
    | cons a t ih =>
      intro hw; obtain ⟨ha_m, ha_l⟩ := ha a (hw a List.mem_cons_self)
      obtain ⟨ht_m, ht_l⟩ := ih fun b hb ↦ hw b (List.mem_cons_of_mem a hb)
      rw [List.prod_cons, List.length_cons, Nat.mul_succ]
      exact ⟨Subgroup.mul_mem _ ha_m ht_m,
        (wordLength_mul_le_of_mem_closure ha_m ht_m).trans (by omega)⟩
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun g hg ↦ ?_⟩
  have hg' : g ∈ Submonoid.closure (symmUnit S₁) := by
    rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure]
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hg'
  rw [wordLength_def, wordLength_def, ← hlen, ← hw.2]; exact (hword w hw.1).2

/-- Generator-change bound: for finite $S_1 \subseteq \langle S_2 \rangle$, there exists
$K > 0$ with $\tau_{S_2}(g) \le K \tau_{S_1}(g)$ for all $g \in \langle S_1 \rangle$. -/
theorem exists_wordTranslationLength_le_mul_of_subset_closure {G : Type*}
    [Group G] {S₁ S₂ : Set G} (hFin : S₁.Finite) (hSub : S₁ ⊆ Subgroup.closure S₂) :
    ∃ K : ℕ, 0 < K ∧ ∀ g ∈ Subgroup.closure S₁,
      wordTranslationLength S₂ g ≤ (K : ℝ) * wordTranslationLength S₁ g := by
  obtain ⟨K, hK_pos, hK⟩ := exists_wordLength_le_mul_of_subset_closure hFin hSub
  refine ⟨K, hK_pos, fun g hg ↦ le_of_tendsto_of_tendsto
    (tendsto_wordTranslationLength ((Subgroup.closure_le _).mpr hSub hg))
    (tendsto_const_nhds.mul (tendsto_wordTranslationLength hg)) ?_⟩
  filter_upwards with n; rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right
    (mod_cast hK (g ^ n) (Subgroup.pow_mem _ hg n)) (Nat.cast_nonneg n)

/-- Vanishing of $\tau_S(g)$ is invariant across finite subsets generating the same subgroup. -/
theorem wordTranslationLength_eq_zero_iff_of_closure_eq {G : Type*} [Group G]
    {S₁ S₂ : Set G} (hFin₁ : S₁.Finite) (hFin₂ : S₂.Finite)
    (hcl : Subgroup.closure S₁ = Subgroup.closure S₂) {g : G}
    (hg : g ∈ Subgroup.closure S₁) :
    wordTranslationLength S₁ g = 0 ↔ wordTranslationLength S₂ g = 0 := by
  obtain ⟨K₁, _, hK₁⟩ :=
    exists_wordTranslationLength_le_mul_of_subset_closure hFin₁ (hcl ▸ Subgroup.subset_closure)
  obtain ⟨K₂, _, hK₂⟩ :=
    exists_wordTranslationLength_le_mul_of_subset_closure hFin₂ (hcl.symm ▸ Subgroup.subset_closure)
  exact ⟨fun h1 ↦ le_antisymm (by simpa [h1] using hK₁ g hg) (wordTranslationLength_nonneg S₂ g),
    fun h2 ↦ le_antisymm (by simpa [h2] using hK₂ g (hcl ▸ hg)) (wordTranslationLength_nonneg S₁ g)⟩

end HomAndSubgroupBounds

section ElementDistortion
variable {G : Type*} [Group G]

private lemma image_val_preimage_eq {H : Subgroup G} {S : Set G} (hSH : S ⊆ H) :
    (Subtype.val : H → G) '' (Subtype.val ⁻¹' S) = S := by
  ext x; simp only [Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hSH hx⟩, hx, rfl⟩⟩

/-- An element $g \in G$ is *distorted* in $G$ (Gromov) if there exists a finite subset
$S \subseteq G$ with $g \in \langle S \rangle$ and $\tau_S(g) = 0$. -/
def IsDistortedElement (g : G) : Prop :=
  ∃ S : Set G, S.Finite ∧ g ∈ Subgroup.closure S ∧ wordTranslationLength S g = 0

/-- Definitional unfolding of `Group.IsDistortedElement`. -/
lemma isDistortedElement_def (g : G) : IsDistortedElement g =
    (∃ S : Set G, S.Finite ∧ g ∈ Subgroup.closure S ∧ wordTranslationLength S g = 0) := rfl

/-- Logical characterization of `Group.IsDistortedElement`. -/
@[grind =] lemma isDistortedElement_iff {g : G} : IsDistortedElement g ↔
    ∃ S : Set G, S.Finite ∧ g ∈ Subgroup.closure S ∧ wordTranslationLength S g = 0 := Iff.rfl

/-- Characterization of `Group.IsDistortedElement` via finitely generated subgroups. -/
theorem isDistortedElement_iff_exists_fg_subgroup (g : G) :
    IsDistortedElement g ↔
      ∃ (H : Subgroup G), H.FG ∧ ∃ hg : g ∈ H,
        ∀ S : Set H, S.Finite → Subgroup.closure S = ⊤ → wordTranslationLength S ⟨g, hg⟩ = 0 := by
  refine ⟨fun ⟨S, hS, hg, hτ⟩ ↦ ⟨Subgroup.closure S, (Subgroup.fg_iff _).mpr ⟨S, rfl, hS⟩, hg,
      fun T hT hTgen ↦ ?_⟩, fun ⟨H, _, hg, hfor⟩ ↦ ?_⟩
  · set H := Subgroup.closure S; let S_H : Set H := Subtype.val ⁻¹' S
    have hval := image_val_preimage_eq (Subgroup.subset_closure : S ⊆ H)
    have hgen : Subgroup.closure S_H = ⊤ := Subgroup.map_injective H.subtype_injective <| by
      rw [MonoidHom.map_closure, Subgroup.map_top, H.subtype_range]; exact hval.symm ▸ rfl
    exact (wordTranslationLength_eq_zero_iff_of_closure_eq
      (hS.preimage Subtype.val_injective.injOn) hT (hgen.trans hTgen.symm)
      (hgen ▸ Subgroup.mem_top _)).mp (by
        rw [← wordTranslationLength_image_subtypeVal H S_H ⟨g, hg⟩, hval, hτ])
  · obtain ⟨S, hS, hSgen⟩ := Group.exists_finite_of_isMulFG H
    refine ⟨(Subtype.val : H → G) '' S, hS.image _, ?_,
      (wordTranslationLength_image_subtypeVal H S ⟨g, hg⟩).trans (hfor S hS hSgen)⟩
    change H.subtype ⟨g, hg⟩ ∈ Subgroup.closure (H.subtype '' S)
    rw [← MonoidHom.map_closure]
    exact Subgroup.mem_map_of_mem H.subtype (hSgen ▸ Subgroup.mem_top _)

/-- An element $g \in G$ is *distorted in* $H \le G$ if $g \in H$ and distorted in $H$. -/
def IsDistortedIn (H : Subgroup G) (g : G) : Prop :=
  ∃ hg : g ∈ H, IsDistortedElement (⟨g, hg⟩ : H)

/-- Definitional unfolding of `Group.IsDistortedIn`. -/
lemma isDistortedIn_def (H : Subgroup G) (g : G) : IsDistortedIn H g =
    (∃ hg : g ∈ H, IsDistortedElement (⟨g, hg⟩ : H)) := rfl

/-- Logical characterization of `Group.IsDistortedIn`. -/
@[grind =] lemma isDistortedIn_iff {H : Subgroup G} {g : G} :
    IsDistortedIn H g ↔ ∃ hg : g ∈ H, IsDistortedElement (⟨g, hg⟩ : H) := Iff.rfl

/-- Characterization of `Group.IsDistortedIn H g` by a finite subset $S \subseteq H$. -/
theorem isDistortedIn_iff_exists_finite_subset {H : Subgroup G} {g : G} :
    IsDistortedIn H g ↔
      ∃ S : Set G, S.Finite ∧ S ⊆ H ∧ g ∈ Subgroup.closure S ∧ wordTranslationLength S g = 0 := by
  refine ⟨fun ⟨hg, S_H, hS_H, hg_H, hτ⟩ ↦ ⟨(Subtype.val : H → G) '' S_H, hS_H.image _,
      fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.property, ?_,
      (wordTranslationLength_image_subtypeVal H S_H ⟨g, hg⟩).trans hτ⟩,
    fun ⟨S, hS, hSH, hgS, hτ⟩ ↦ ?_⟩
  · change H.subtype ⟨g, hg⟩ ∈ Subgroup.closure (H.subtype '' S_H)
    rw [← MonoidHom.map_closure]; exact Subgroup.mem_map_of_mem H.subtype hg_H
  · have hg : g ∈ H := (Subgroup.closure_le _).mpr hSH hgS
    have hval := image_val_preimage_eq hSH
    refine ⟨hg, Subtype.val ⁻¹' S, hS.preimage Subtype.val_injective.injOn, ?_,
      by rw [← wordTranslationLength_image_subtypeVal H (Subtype.val ⁻¹' S) ⟨g, hg⟩, hval, hτ]⟩
    have hmem : H.subtype ⟨g, hg⟩ ∈ (Subgroup.closure (Subtype.val ⁻¹' S)).map H.subtype := by
      rw [MonoidHom.map_closure]; exact hval.symm ▸ hgS
    rwa [Subgroup.mem_map_iff_mem H.subtype_injective] at hmem

/-- Distortion in `⊤ : Subgroup G` is equivalent to distortion in $G$. -/
@[simp, grind =] theorem isDistortedIn_top_iff {g : G} :
    IsDistortedIn (⊤ : Subgroup G) g ↔ IsDistortedElement g := by
  rw [isDistortedIn_iff_exists_finite_subset, isDistortedElement_iff]; simp

/-- An element $g \in G$ is *infinite-order distorted* if it has infinite order and is distorted. -/
def IsInfiniteOrderDistorted (g : G) : Prop :=
  ¬ IsOfFinOrder g ∧ IsDistortedElement g

/-- Definitional unfolding of `Group.IsInfiniteOrderDistorted`. -/
lemma isInfiniteOrderDistorted_def (g : G) : IsInfiniteOrderDistorted g =
    (¬ IsOfFinOrder g ∧ IsDistortedElement g) := rfl

/-- Logical characterization of `Group.IsInfiniteOrderDistorted`. -/
@[simp, grind =] lemma isInfiniteOrderDistorted_iff {g : G} :
    IsInfiniteOrderDistorted g ↔ ¬ IsOfFinOrder g ∧ IsDistortedElement g := Iff.rfl

/-- The identity element $1 \in G$ is distorted in $G$. -/
@[simp] theorem IsDistortedElement.one : IsDistortedElement (1 : G) :=
  ⟨∅, Set.finite_empty, Subgroup.one_mem _, wordTranslationLength_one ∅⟩

/-- Every finite-order element $g \in G$ is distorted in $G$. -/
theorem IsDistortedElement.of_isOfFinOrder {g : G} (hg : IsOfFinOrder g) :
    IsDistortedElement g :=
  ⟨{g}, Set.finite_singleton g, Subgroup.subset_closure rfl,
    wordTranslationLength_eq_zero_of_isOfFinOrder hg⟩

/-- Inversion preserves element distortion. -/
theorem IsDistortedElement.inv {g : G} (hg : IsDistortedElement g) :
    IsDistortedElement g⁻¹ :=
  let ⟨S, hS, hgS, hτ⟩ := hg
  ⟨S, hS, Subgroup.inv_mem _ hgS, by simpa [wordTranslationLength_inv] using hτ⟩

/-- Integer powers preserve element distortion. -/
theorem IsDistortedElement.zpow {g : G} (hg : IsDistortedElement g) (k : ℤ) :
    IsDistortedElement (g ^ k) :=
  let ⟨S, hS, hgS, hτ⟩ := hg
  ⟨S, hS, Subgroup.zpow_mem _ hgS k, by rw [wordTranslationLength_zpow hgS k, hτ, mul_zero]⟩

/-- Conjugation preserves element distortion. -/
theorem IsDistortedElement.conj {g : G} (hg : IsDistortedElement g) (h : G) :
    IsDistortedElement (h * g * h⁻¹) := by
  obtain ⟨S, hS, hgS, hτ⟩ := hg
  obtain ⟨K, _, hK⟩ := exists_wordTranslationLength_le_mul_of_subset_closure hS
    ((Set.subset_insert h S).trans Subgroup.subset_closure)
  have hgS' : g ∈ Subgroup.closure (insert h S) := Subgroup.closure_mono (Set.subset_insert h S) hgS
  have hhS' : h ∈ Subgroup.closure (insert h S) := Subgroup.subset_closure (Set.mem_insert h S)
  refine ⟨insert h S, hS.insert h,
    Subgroup.mul_mem _ (Subgroup.mul_mem _ hhS' hgS') (Subgroup.inv_mem _ hhS'), ?_⟩
  rw [wordTranslationLength_conj hgS' hhS']
  exact le_antisymm (by simpa [hτ] using hK g hgS) (wordTranslationLength_nonneg _ _)

/-- Group homomorphisms preserve element distortion. -/
theorem IsDistortedElement.map {H : Type*} [Group H] (φ : G →* H) {g : G}
    (hg : IsDistortedElement g) : IsDistortedElement (φ g) :=
  let ⟨S, hS, hgS, hτ⟩ := hg
  ⟨φ '' S, hS.image φ, by rw [← MonoidHom.map_closure]; exact Subgroup.mem_map_of_mem φ hgS,
    le_antisymm ((wordTranslationLength_map_le φ hgS).trans_eq hτ)
      (wordTranslationLength_nonneg _ _)⟩

/-- Injective group homomorphisms preserve infinite-order element distortion. -/
theorem IsInfiniteOrderDistorted.map_injective {H : Type*} [Group H] (φ : G →* H)
    (hφ : Function.Injective φ) {g : G} (hg : IsInfiniteOrderDistorted g) :
    IsInfiniteOrderDistorted (φ g) :=
  ⟨mt hφ.isOfFinOrder_iff.mp hg.1, hg.2.map φ⟩

/-- Relative distortion is monotone along subgroup inclusions $H_1 \le H_2$. -/
theorem IsDistortedIn.mono {H₁ H₂ : Subgroup G} {g : G} (hH : H₁ ≤ H₂)
    (hg : IsDistortedIn H₁ g) : IsDistortedIn H₂ g := by
  obtain ⟨S, hS, hSH₁, hgS, hτ⟩ := isDistortedIn_iff_exists_finite_subset.mp hg
  exact isDistortedIn_iff_exists_finite_subset.mpr ⟨S, hS, hSH₁.trans hH, hgS, hτ⟩

/-- Logarithmic subsequence criterion for `Group.IsDistortedElement`. -/
theorem isDistortedElement_of_zpow_mul_le_log {S : Set G} (hS : S.Finite) {g : G}
    (hg : g ∈ Subgroup.closure S) {m : ℤ} (hm : m ≠ 0) {u : ℕ → ℕ} (hu : StrictMono u)
    {C : ℝ} (hbound : ∀ᶠ i in Filter.atTop,
      (wordLength S (g ^ (m * (u i : ℤ))) : ℝ) ≤ C * Real.log (u i : ℝ)) :
    IsDistortedElement g :=
  ⟨S, hS, hg, wordTranslationLength_eq_zero_of_zpow_mul_le_log hg hm hu hbound⟩

/-- Logarithmic subsequence criterion for `Group.IsDistortedIn H g`. -/
theorem isDistortedIn_of_zpow_mul_le_log {H : Subgroup G} {S : Set G}
    (hS : S.Finite) (hSH : S ⊆ H) {g : G} (hg : g ∈ Subgroup.closure S) {m : ℤ}
    (hm : m ≠ 0) {u : ℕ → ℕ} (hu : StrictMono u) {C : ℝ}
    (hbound : ∀ᶠ i in Filter.atTop,
      (wordLength S (g ^ (m * (u i : ℤ))) : ℝ) ≤ C * Real.log (u i : ℝ)) :
    IsDistortedIn H g :=
  isDistortedIn_iff_exists_finite_subset.mpr
    ⟨S, hS, hSH, hg, wordTranslationLength_eq_zero_of_zpow_mul_le_log hg hm hu hbound⟩

end ElementDistortion

section RealCharacterObstruction

/-- Homomorphism obstruction: if $\varphi : G \to (\mathbb{R}, +)$ satisfies $\varphi(g) \ne 0$,
then $\tau_S(g) > 0$ for every finite $S \subseteq G$ with $g \in \langle S \rangle$. -/
theorem wordTranslationLength_pos_of_hom_multiplicative_real {G : Type*} [Group G]
    {S : Set G} (hS : S.Finite) {g : G} (hg : g ∈ Subgroup.closure S)
    (φ : G →* Multiplicative ℝ) (hφ : Multiplicative.toAdd (φ g) ≠ 0) :
    0 < wordTranslationLength S g := by
  classical
  let M : ℝ := 1 + ∑ s ∈ hS.toFinset, |Multiplicative.toAdd (φ s)|
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have ha : ∀ a ∈ symmUnit S, |Multiplicative.toAdd (φ a)| ≤ M := fun a ha ↦ by
    have hs : ∀ s ∈ S, |Multiplicative.toAdd (φ s)| ≤ M := fun s hs ↦ by
      linarith [Finset.single_le_sum (f := fun t ↦ |Multiplicative.toAdd (φ t)|)
        (fun _ _ ↦ abs_nonneg _) (hS.mem_toFinset.mpr hs)]
    rcases mem_symmUnit_iff.mp ha with h1 | h2 | rfl
    · exact hs a h1
    · simpa [map_inv, toAdd_inv, abs_neg] using hs a⁻¹ h2
    · simpa using hM.le
  have hword : ∀ w : List G, (∀ a ∈ w, a ∈ symmUnit S) →
      |Multiplicative.toAdd (φ w.prod)| ≤ (w.length : ℝ) * M := fun w ↦ by
    induction w with
    | nil => exact fun _ ↦ by simp
    | cons a t ih =>
      intro hw; have haM := ha a (hw a List.mem_cons_self)
      have htM := ih fun b hb ↦ hw b (List.mem_cons_of_mem a hb)
      rw [List.prod_cons, map_mul, toAdd_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
      exact (abs_add_le _ _).trans (by linarith)
  refine lt_of_lt_of_le (div_pos (abs_pos.mpr hφ) hM)
    (le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_wordTranslationLength hg) ?_)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hgn' : g ^ n ∈ Submonoid.closure (symmUnit S) := by
    rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure]
    exact Subgroup.pow_mem _ hg n
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hgn'
  have hb := hword w hw.1
  rw [hw.2, hlen, ← wordLength_def, map_pow, toAdd_pow, nsmul_eq_mul, abs_mul, Nat.abs_cast] at hb
  rw [div_le_div_iff₀ hM (Nat.cast_pos.mpr hn)]; linarith

/-- Any element with nonzero image under a real character $G \to (\mathbb{R}, +)$ is undistorted
in $G$. -/
theorem not_isDistortedElement_of_hom_multiplicative_real {G : Type*} [Group G]
    {g : G} (φ : G →* Multiplicative ℝ) (hφ : Multiplicative.toAdd (φ g) ≠ 0) :
    ¬ IsDistortedElement g := fun ⟨_, hS, hg, hτ⟩ ↦
  (wordTranslationLength_pos_of_hom_multiplicative_real hS hg φ hφ).ne' hτ

/-- The identity $1$ (`0` in $\mathbb{Z}$) is the unique distorted element of `Multiplicative ℤ`. -/
theorem isDistortedElement_multiplicative_int_iff (x : Multiplicative ℤ) :
    IsDistortedElement x ↔ x = 1 := by
  refine ⟨fun hx ↦ by_contra fun hne ↦ ?_, fun hx ↦ hx ▸ IsDistortedElement.one⟩
  let φ : Multiplicative ℤ →* Multiplicative ℝ := (Int.castAddHom ℝ).toMultiplicative
  exact not_isDistortedElement_of_hom_multiplicative_real φ
    (Int.cast_ne_zero.mpr fun h ↦ hne (congrArg Multiplicative.ofAdd h)) hx

/-- The infinite cyclic group `Multiplicative ℤ` contains no infinite-order distorted elements. -/
theorem not_isInfiniteOrderDistorted_multiplicative_int (x : Multiplicative ℤ) :
    ¬ IsInfiniteOrderDistorted x := fun ⟨hinf, hdist⟩ ↦
  hinf ((isDistortedElement_multiplicative_int_iff x).mp hdist ▸ IsOfFinOrder.one)

end RealCharacterObstruction

section DyadicAffineWitness

/-- Unit translation $\tau(x) = x + 1$ in `Equiv.Perm ℚ`. -/
def dyadicTransPerm : Equiv.Perm ℚ := Equiv.addRight (1 : ℚ)

/-- Evaluation of `Group.dyadicTransPerm` on $x \in \mathbb{Q}$. -/
@[simp] lemma dyadicTransPerm_apply (x : ℚ) : dyadicTransPerm x = x + 1 := rfl

/-- Evaluation of `Group.dyadicTransPerm.symm` on $x \in \mathbb{Q}$. -/
@[simp] lemma dyadicTransPerm_symm_apply (x : ℚ) : dyadicTransPerm.symm x = x - 1 :=
  (sub_eq_add_neg x 1).symm

/-- Doubling permutation $\delta(x) = 2 x$ in `Equiv.Perm ℚ`. -/
def dyadicDoublePerm : Equiv.Perm ℚ where
  toFun := (2 * ·)
  invFun := (· / 2)
  left_inv _ := by ring
  right_inv _ := by ring

/-- Evaluation of `Group.dyadicDoublePerm` on $x \in \mathbb{Q}$. -/
@[simp] lemma dyadicDoublePerm_apply (x : ℚ) : dyadicDoublePerm x = 2 * x := rfl

/-- Evaluation of `Group.dyadicDoublePerm.symm` on $x \in \mathbb{Q}$. -/
@[simp] lemma dyadicDoublePerm_symm_apply (x : ℚ) : dyadicDoublePerm.symm x = x / 2 := rfl

private lemma dyadicTransPerm_pow_apply (n : ℕ) (x : ℚ) :
    (dyadicTransPerm ^ n) x = x + n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, dyadicTransPerm_apply, ih, Nat.cast_succ]; ring

private lemma dyadicTransPerm_zpow_apply (k : ℤ) (x : ℚ) :
    (dyadicTransPerm ^ k) x = x + k := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using dyadicTransPerm_pow_apply n x
  · rw [zpow_neg, zpow_natCast]; change (dyadicTransPerm ^ n).symm x = x + (-(n : ℚ))
    rw [Equiv.symm_apply_eq, dyadicTransPerm_pow_apply]; ring

private lemma dyadicDoublePerm_pow_apply (k : ℕ) (x : ℚ) :
    (dyadicDoublePerm ^ k) x = 2 ^ k * x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, dyadicDoublePerm_apply, ih, pow_succ]; ring

private lemma dyadicDoublePerm_inv_pow_apply (k : ℕ) (x : ℚ) :
    ((dyadicDoublePerm ^ k)⁻¹) x = x / 2 ^ k := by
  change (dyadicDoublePerm ^ k).symm x = x / 2 ^ k
  rw [Equiv.symm_apply_eq, dyadicDoublePerm_pow_apply]; field_simp

/-- Conjugation scaling identity $\delta^k \tau \delta^{-k} = \tau^{2^k}$ in `Equiv.Perm ℚ`. -/
theorem dyadicDoublePerm_pow_conj_dyadicTransPerm (k : ℕ) :
    dyadicDoublePerm ^ k * dyadicTransPerm * (dyadicDoublePerm ^ k)⁻¹ =
      dyadicTransPerm ^ (2 ^ k) := by
  ext x; simp only [Equiv.Perm.mul_apply, dyadicDoublePerm_inv_pow_apply, dyadicTransPerm_apply,
    dyadicDoublePerm_pow_apply, dyadicTransPerm_pow_apply, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- `Group.dyadicTransPerm` has infinite order in `Equiv.Perm ℚ`. -/
theorem not_isOfFinOrder_dyadicTransPerm :
    ¬ IsOfFinOrder dyadicTransPerm := fun hfin ↦ by
  obtain ⟨n, hn, hpow⟩ := hfin.exists_pow_eq_one
  have h0 := congrArg (fun p : Equiv.Perm ℚ ↦ p 0) hpow
  simp only [dyadicTransPerm_pow_apply, Equiv.Perm.one_apply, zero_add, Nat.cast_eq_zero] at h0
  exact hn.ne' h0

/-- Positive witness: `Group.dyadicTransPerm` is distorted in `Equiv.Perm ℚ`. -/
theorem isDistortedElement_dyadicTransPerm :
    IsDistortedElement dyadicTransPerm := by
  let S : Set (Equiv.Perm ℚ) := {dyadicTransPerm, dyadicDoublePerm}
  have hτ : dyadicTransPerm ∈ Subgroup.closure S := Subgroup.subset_closure (by simp [S])
  have hδ : dyadicDoublePerm ∈ Subgroup.closure S := Subgroup.subset_closure (by simp [S])
  have hδp : ∀ k : ℕ, wordLength S (dyadicDoublePerm ^ k) ≤ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := wordLength_mul_le_of_mem_closure (Subgroup.pow_mem _ hδ k) hδ
      have h2 := wordLength_le_one_of_mem (by simp [S] : dyadicDoublePerm ∈ S)
      rw [pow_succ]; omega
  refine isDistortedElement_of_zpow_mul_le_log ((Set.finite_singleton _).insert _) hτ one_ne_zero
    (fun _ _ h ↦ Nat.pow_lt_pow_right one_lt_two h) (C := 3 / Real.log 2) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk1
  have hlen : wordLength S (dyadicTransPerm ^ (1 * ((2 ^ k : ℕ) : ℤ))) ≤ 2 * k + 1 := by
    rw [one_mul, zpow_natCast, ← dyadicDoublePerm_pow_conj_dyadicTransPerm k]
    have h1 := wordLength_mul_le_of_mem_closure (Subgroup.mul_mem _ (Subgroup.pow_mem _ hδ k) hτ)
      (Subgroup.inv_mem _ (Subgroup.pow_mem _ hδ k))
    have h2 := wordLength_mul_le_of_mem_closure (Subgroup.pow_mem _ hδ k) hτ
    have hτ1 := wordLength_le_one_of_mem (by simp [S] : dyadicTransPerm ∈ S)
    rw [wordLength_inv] at h1; have := hδp k; omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc (wordLength S (dyadicTransPerm ^ (1 * ((2 ^ k : ℕ) : ℤ))) : ℝ)
      ≤ 2 * (k : ℝ) + 1 := mod_cast hlen
    _ ≤ 3 * (k : ℝ) := by linarith [(Nat.one_le_cast.mpr hk1 : (1 : ℝ) ≤ k)]
    _ = (3 / Real.log 2) * Real.log ((2 ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; field_simp

/-- Positive witness: `Group.dyadicTransPerm` is infinite-order distorted in `Equiv.Perm ℚ`. -/
theorem isInfiniteOrderDistorted_dyadicTransPerm :
    IsInfiniteOrderDistorted dyadicTransPerm :=
  ⟨not_isOfFinOrder_dyadicTransPerm, isDistortedElement_dyadicTransPerm⟩

/-- Negative witness: `Group.dyadicTransPerm` is distorted in `Equiv.Perm ℚ`, yet not distorted in
its cyclic subgroup `Subgroup.zpowers dyadicTransPerm`. -/
theorem not_isDistortedIn_zpowers_dyadicTransPerm :
    ¬ IsDistortedIn (Subgroup.zpowers dyadicTransPerm) dyadicTransPerm := fun ⟨_, hdist⟩ ↦ by
  let φ : Subgroup.zpowers dyadicTransPerm →* Multiplicative ℝ :=
    { toFun := fun f ↦ Multiplicative.ofAdd ((f.val 0 : ℚ) : ℝ)
      map_one' := by simp
      map_mul' := fun f g ↦ by
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp f.property
        obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.mp g.property
        rw [← ofAdd_add, show (f * g).val 0 = f.val 0 + g.val 0 by
          change f.val (g.val 0) = f.val 0 + g.val 0
          rw [← hk, ← hl, dyadicTransPerm_zpow_apply, dyadicTransPerm_zpow_apply,
            dyadicTransPerm_zpow_apply]; ring, Rat.cast_add] }
  exact not_isDistortedElement_of_hom_multiplicative_real φ (by simp [φ]) hdist

end DyadicAffineWitness

end Group
