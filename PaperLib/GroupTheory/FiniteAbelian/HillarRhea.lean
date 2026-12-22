module

public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm

import PaperLib.GroupTheory.FiniteAbelian.AutomorphismBound
import PaperLib.GroupTheory.FiniteAbelian.YehSubgroupCount

/-!
# Hillar–Rhea Automorphism Counting Formula for Finite Abelian Groups

Exact cardinality formulas for automorphism groups of finite additive abelian groups in the
non-decreasing prime-power exponent convention of Hillar and Rhea (2007):
1. **Structural block-boundary indices**: 1-indexed upper and lower block-boundary indices
   `AddCommGroup.hillarRheaMaxIdx` ($d_k = |\{l \mid e_l \le e_k\}|$) and
   `AddCommGroup.hillarRheaMinIdx` ($c_k = |\{l \mid e_l < e_k\}| + 1$), together with exact
   monotonicity, constant-tuple, strict-monotonicity, and block-interval characterizations.
2. **Hillar–Rhea $p$-group formula**: `AddCommGroup.card_addAut_pi_zmod_prime_pow_hillarRhea`,
   expressing $|\mathrm{AddAut}(\prod_{k=0}^{r-1} \mathbb{Z}/p^{e_k}\mathbb{Z})|$ for prime $p$ and
   $1 \le e_0 \le \cdots \le e_{r-1}$ as a three-product formula in $d_k$ and $c_k$, together with
   homocyclic and elementary-abelian specializations.
3. **Primary-component factorization and concrete evaluations**: pairwise-coprime indexed product
   multiplicativity `AddAut.card_pi_of_pairwise_coprime`, primary Sylow product factorization
   `AddCommGroup.card_addAut_eq_prod_primaryComponent`, and concrete evaluations on
   $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$,
   $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$, and
   $\mathbb{Z}/6\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$.

## Main declarations

- **Structural block-boundary indices**: `AddCommGroup.hillarRheaMaxIdx`,
  `AddCommGroup.hillarRheaMaxIdx_def`, `AddCommGroup.hillarRheaMaxIdx_le`,
  `AddCommGroup.hillarRheaMaxIdx_eq_of_eq`, `AddCommGroup.hillarRheaMaxIdx_const`,
  `AddCommGroup.sub_hillarRheaMaxIdx_eq_card_filter_lt`,
  `AddCommGroup.lt_hillarRheaMaxIdx_iff_of_monotone`,
  `AddCommGroup.le_hillarRheaMaxIdx_of_monotone`,
  `AddCommGroup.hillarRheaMaxIdx_of_strictMono`,
  `AddCommGroup.hillarRheaMinIdx`, `AddCommGroup.hillarRheaMinIdx_def`,
  `AddCommGroup.one_le_hillarRheaMinIdx`, `AddCommGroup.hillarRheaMinIdx_le`,
  `AddCommGroup.hillarRheaMinIdx_eq_of_eq`, `AddCommGroup.hillarRheaMinIdx_const`,
  `AddCommGroup.add_one_sub_hillarRheaMinIdx_eq_card_filter_le`,
  `AddCommGroup.hillarRheaMinIdx_le_add_one_iff_of_monotone`,
  `AddCommGroup.hillarRheaMinIdx_le_of_monotone`,
  `AddCommGroup.hillarRheaMinIdx_of_strictMono`,
  `AddCommGroup.hillarRheaMinIdx_le_hillarRheaMaxIdx_of_monotone`,
  `AddCommGroup.eq_iff_hillarRheaMinIdx_le_and_le_hillarRheaMaxIdx`.
- **Hillar–Rhea $p$-group theorem and homocyclic corollaries**:
  `AddCommGroup.card_addAut_pi_zmod_prime_pow_hillarRhea`,
  `AddCommGroup.card_addAut_fin_pi_zmod_prime_pow`,
  `AddCommGroup.card_addAut_fin_pi_zmod_prime`.
- **Primary-component factorization and concrete evaluations**:
  `AddAut.card_pi_of_pairwise_coprime`,
  `AddCommGroup.card_addAut_eq_prod_primaryComponent`,
  `AddCommGroup.card_addAut_zmod_three_prod_zmod_three`,
  `AddCommGroup.card_addAut_zmod_two_prod_zmod_four`,
  `AddCommGroup.card_addAut_zmod_six_prod_zmod_six`.

## References

* Baojun Li, Timur Nasybullov, Vyacheslav Zadvornov, *Comparison of addition and multiplication
  in a skew brace*, arXiv:2511.22322 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace AddCommGroup

/-! ### 1. Structural block-boundary indices `hillarRheaMaxIdx` and `hillarRheaMinIdx` -/

section Indices

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun a ↦ ¬ p a).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h),
    Finset.filter_union_filter_not_eq]

/-- The 1-indexed *Hillar–Rhea upper block index* $d_k = |\{l \in \mathrm{Fin}\,r \mid e_l \le
e_k\}|$ associated with an exponent tuple $e : \mathrm{Fin}\,r \to \mathbb{N}$ at coordinate $k$.
When $e$ is monotone (`Monotone e`), $d_k$ equals $\max\{l + 1 \mid e_l = e_k\}$. -/
def hillarRheaMaxIdx {r : ℕ} (e : Fin r → ℕ) (k : Fin r) : ℕ :=
  (Finset.univ.filter fun l : Fin r ↦ e l ≤ e k).card

/-- Definitional unfolding of `AddCommGroup.hillarRheaMaxIdx`. -/
theorem hillarRheaMaxIdx_def {r : ℕ} (e : Fin r → ℕ) (k : Fin r) :
    hillarRheaMaxIdx e k = (Finset.univ.filter fun l : Fin r ↦ e l ≤ e k).card := (rfl)

/-- For every tuple $e : \mathrm{Fin}\,r \to \mathbb{N}$ and index $k$, `hillarRheaMaxIdx e k ≤ r`.
-/
theorem hillarRheaMaxIdx_le {r : ℕ} (e : Fin r → ℕ) (k : Fin r) :
    hillarRheaMaxIdx e k ≤ r := by
  rw [hillarRheaMaxIdx_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Coordinates with equal exponent values have equal `hillarRheaMaxIdx`. -/
theorem hillarRheaMaxIdx_eq_of_eq {r : ℕ} (e : Fin r → ℕ) {k l : Fin r} (h : e l = e k) :
    hillarRheaMaxIdx e l = hillarRheaMaxIdx e k := by
  simp only [hillarRheaMaxIdx_def, h]

/-- For a constant exponent tuple, `hillarRheaMaxIdx` equals the rank $r$. -/
@[simp]
theorem hillarRheaMaxIdx_const {r : ℕ} (c : ℕ) (k : Fin r) :
    hillarRheaMaxIdx (fun _ : Fin r ↦ c) k = r := by
  simp [hillarRheaMaxIdx_def]

/-- Complementary count for `hillarRheaMaxIdx`: $r - d_k$ counts the indices $l$ with $e_k < e_l$.
-/
theorem sub_hillarRheaMaxIdx_eq_card_filter_lt {r : ℕ} (e : Fin r → ℕ) (k : Fin r) :
    r - hillarRheaMaxIdx e k = (Finset.univ.filter fun l : Fin r ↦ e k < e l).card := by
  have htot :=
    card_filter_add_card_filter_not (Finset.univ : Finset (Fin r)) (fun l ↦ e l ≤ e k)
  rw [Finset.card_univ, Fintype.card_fin, ← hillarRheaMaxIdx_def e k,
    show (Finset.univ.filter fun l : Fin r ↦ ¬ e l ≤ e k) =
      Finset.univ.filter fun l : Fin r ↦ e k < e l by ext l; simp [not_le]] at htot
  omega

private lemma hillarRheaMaxIdx_eq_yehThreshold_succ {r : ℕ} (e : Fin r → ℕ) (k : Fin r) :
    hillarRheaMaxIdx e k = yehThreshold e (e k + 1) := by
  rw [hillarRheaMaxIdx_def, yehThreshold_def]
  refine congrArg Finset.card ?_
  ext l; simp

/-- For monotone $e : \mathrm{Fin}\,r \to \mathbb{N}$, $l < d_k \iff e_l \le e_k$. -/
theorem lt_hillarRheaMaxIdx_iff_of_monotone {r : ℕ} {e : Fin r → ℕ} (he : Monotone e)
    (k l : Fin r) : l.val < hillarRheaMaxIdx e k ↔ e l ≤ e k := by
  rw [hillarRheaMaxIdx_eq_yehThreshold_succ, lt_yehThreshold_iff_of_monotone he, Nat.lt_succ_iff]

/-- For monotone $e : \mathrm{Fin}\,r \to \mathbb{N}$, $k + 1 \le d_k$ for every
$k : \mathrm{Fin}\,r$. -/
theorem le_hillarRheaMaxIdx_of_monotone {r : ℕ} {e : Fin r → ℕ} (he : Monotone e)
    (k : Fin r) : k.val + 1 ≤ hillarRheaMaxIdx e k :=
  Nat.succ_le_of_lt ((lt_hillarRheaMaxIdx_iff_of_monotone he k k).mpr le_rfl)

/-- For strictly monotone $e : \mathrm{Fin}\,r \to \mathbb{N}$, $d_k = k + 1$ for every $k$. -/
theorem hillarRheaMaxIdx_of_strictMono {r : ℕ} {e : Fin r → ℕ} (he : StrictMono e)
    (k : Fin r) : hillarRheaMaxIdx e k = k.val + 1 := by
  have hset : (Finset.univ.filter fun l : Fin r ↦ e l ≤ e k) = Finset.Iic k := by
    ext l; simp [he.le_iff_le]
  rw [hillarRheaMaxIdx_def, hset, Fin.card_Iic]

/-- The 1-indexed *Hillar–Rhea lower block index* $c_k = |\{l \in \mathrm{Fin}\,r \mid e_l <
e_k\}| + 1$ associated with an exponent tuple $e : \mathrm{Fin}\,r \to \mathbb{N}$ at coordinate
$k$. When $e$ is monotone (`Monotone e`), $c_k$ equals $\min\{l + 1 \mid e_l = e_k\}$. -/
def hillarRheaMinIdx {r : ℕ} (e : Fin r → ℕ) (k : Fin r) : ℕ :=
  (Finset.univ.filter fun l : Fin r ↦ e l < e k).card + 1

/-- Definitional unfolding of `AddCommGroup.hillarRheaMinIdx`. -/
theorem hillarRheaMinIdx_def {r : ℕ} (e : Fin r → ℕ) (k : Fin r) :
    hillarRheaMinIdx e k = (Finset.univ.filter fun l : Fin r ↦ e l < e k).card + 1 := (rfl)

/-- For every tuple $e : \mathrm{Fin}\,r \to \mathbb{N}$ and index $k$, $1 \le c_k$. -/
theorem one_le_hillarRheaMinIdx {r : ℕ} (e : Fin r → ℕ) (k : Fin r) :
    1 ≤ hillarRheaMinIdx e k := by
  rw [hillarRheaMinIdx_def]
  exact Nat.le_add_left 1 _

/-- For every tuple $e : \mathrm{Fin}\,r \to \mathbb{N}$ and index $k$, $c_k \le r$. -/
theorem hillarRheaMinIdx_le {r : ℕ} (e : Fin r → ℕ) (k : Fin r) :
    hillarRheaMinIdx e k ≤ r := by
  rw [hillarRheaMinIdx_def]
  have hsub :
      (Finset.univ.filter fun l : Fin r ↦ e l < e k) ⊆ Finset.univ.erase k := fun l hl ↦
    Finset.mem_erase.mpr ⟨fun hlk ↦ (lt_irrefl (e k)) (hlk ▸ (Finset.mem_filter.mp hl).2),
      Finset.mem_univ l⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin] at hle
  have hlt := k.isLt
  omega

/-- Coordinates with equal exponent values have equal `hillarRheaMinIdx`. -/
theorem hillarRheaMinIdx_eq_of_eq {r : ℕ} (e : Fin r → ℕ) {k l : Fin r} (h : e l = e k) :
    hillarRheaMinIdx e l = hillarRheaMinIdx e k := by
  simp only [hillarRheaMinIdx_def, h]

/-- For a constant exponent tuple, `hillarRheaMinIdx` equals $1$. -/
@[simp]
theorem hillarRheaMinIdx_const {r : ℕ} (c : ℕ) (k : Fin r) :
    hillarRheaMinIdx (fun _ : Fin r ↦ c) k = 1 := by
  simp [hillarRheaMinIdx_def]

/-- Complementary count for `hillarRheaMinIdx`: $r + 1 - c_k$ counts the indices $l$ with
$e_k \le e_l$. -/
theorem add_one_sub_hillarRheaMinIdx_eq_card_filter_le {r : ℕ} (e : Fin r → ℕ) (k : Fin r) :
    r + 1 - hillarRheaMinIdx e k = (Finset.univ.filter fun l : Fin r ↦ e k ≤ e l).card := by
  have htot :=
    card_filter_add_card_filter_not (Finset.univ : Finset (Fin r)) (fun l ↦ e l < e k)
  rw [Finset.card_univ, Fintype.card_fin,
    show (Finset.univ.filter fun l : Fin r ↦ ¬ e l < e k) =
      Finset.univ.filter fun l : Fin r ↦ e k ≤ e l by ext l; simp [not_lt]] at htot
  rw [hillarRheaMinIdx_def]
  omega

private lemma hillarRheaMinIdx_eq_yehThreshold_add_one {r : ℕ} (e : Fin r → ℕ) (k : Fin r) :
    hillarRheaMinIdx e k = yehThreshold e (e k) + 1 := by
  rw [hillarRheaMinIdx_def, yehThreshold_def]

/-- For monotone $e : \mathrm{Fin}\,r \to \mathbb{N}$, $c_k \le l + 1 \iff e_k \le e_l$. -/
theorem hillarRheaMinIdx_le_add_one_iff_of_monotone {r : ℕ} {e : Fin r → ℕ} (he : Monotone e)
    (k l : Fin r) : hillarRheaMinIdx e k ≤ l.val + 1 ↔ e k ≤ e l := by
  rw [hillarRheaMinIdx_eq_yehThreshold_add_one, Nat.add_le_add_iff_right,
    yehThreshold_le_iff_of_monotone he]

/-- For monotone $e : \mathrm{Fin}\,r \to \mathbb{N}$, $c_k \le k + 1$ for every
$k : \mathrm{Fin}\,r$. -/
theorem hillarRheaMinIdx_le_of_monotone {r : ℕ} {e : Fin r → ℕ} (he : Monotone e)
    (k : Fin r) : hillarRheaMinIdx e k ≤ k.val + 1 :=
  (hillarRheaMinIdx_le_add_one_iff_of_monotone he k k).mpr le_rfl

/-- For strictly monotone $e : \mathrm{Fin}\,r \to \mathbb{N}$, $c_k = k + 1$ for every $k$. -/
theorem hillarRheaMinIdx_of_strictMono {r : ℕ} {e : Fin r → ℕ} (he : StrictMono e)
    (k : Fin r) : hillarRheaMinIdx e k = k.val + 1 := by
  have hset : (Finset.univ.filter fun l : Fin r ↦ e l < e k) = Finset.Iio k := by
    ext l; simp [he.lt_iff_lt]
  rw [hillarRheaMinIdx_def, hset, Fin.card_Iio]

/-- For monotone $e : \mathrm{Fin}\,r \to \mathbb{N}$, $c_k \le d_k$ for every
$k : \mathrm{Fin}\,r$. -/
theorem hillarRheaMinIdx_le_hillarRheaMaxIdx_of_monotone {r : ℕ} {e : Fin r → ℕ}
    (he : Monotone e) (k : Fin r) : hillarRheaMinIdx e k ≤ hillarRheaMaxIdx e k :=
  (hillarRheaMinIdx_le_of_monotone he k).trans (le_hillarRheaMaxIdx_of_monotone he k)

/-- **Interval characterization of equal-exponent blocks**: for monotone
$e : \mathrm{Fin}\,r \to \mathbb{N}$ and coordinates $k, l : \mathrm{Fin}\,r$, $e_l = e_k$ if and
only if $c_k \le l + 1 \le d_k$. -/
theorem eq_iff_hillarRheaMinIdx_le_and_le_hillarRheaMaxIdx {r : ℕ} {e : Fin r → ℕ}
    (he : Monotone e) (k l : Fin r) :
    e l = e k ↔ hillarRheaMinIdx e k ≤ l.val + 1 ∧ l.val + 1 ≤ hillarRheaMaxIdx e k := by
  rw [hillarRheaMinIdx_le_add_one_iff_of_monotone he, Nat.succ_le_iff,
    lt_hillarRheaMaxIdx_iff_of_monotone he]
  exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1⟩

end Indices

/-! ### 2. Hillar–Rhea automorphism group cardinality formula for finite abelian $p$-groups -/

section HillarRheaPGroup

private lemma card_nsmulKerSubgroup_pi_zmod_prime_pow {ι : Type*} [Fintype ι] {p a : ℕ}
    (hp : p.Prime) (e : ι → ℕ) :
    Nat.card (nsmulKerSubgroup (∀ l : ι, ZMod (p ^ e l)) (p ^ a)) =
      p ^ ∑ l : ι, min a (e l) := by
  have : ∀ l, NeZero (p ^ e l) := fun l ↦ ⟨pow_ne_zero (e l) hp.ne_zero⟩
  have hpi : nsmulKerSubgroup (∀ l : ι, ZMod (p ^ e l)) (p ^ a) ≃+
      ∀ l : ι, nsmulKerSubgroup (ZMod (p ^ e l)) (p ^ a) :=
    { toFun := fun x l ↦ ⟨x.val l, mem_nsmulKerSubgroup_iff.mpr
        (congrFun (mem_nsmulKerSubgroup_iff.mp x.property) l)⟩
      invFun := fun f ↦ ⟨fun l ↦ (f l).val, mem_nsmulKerSubgroup_iff.mpr
        (funext fun l ↦ mem_nsmulKerSubgroup_iff.mp (f l).property)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  rw [Nat.card_congr hpi.toEquiv, Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [nsmulKerSubgroup_def, IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod, Nat.gcd_comm]
  rcases le_total a (e l) with h | h
  · rw [min_eq_left h, Nat.gcd_eq_left (Nat.pow_dvd_pow p h)]
  · rw [min_eq_right h, Nat.gcd_eq_right (Nat.pow_dvd_pow p h)]

private lemma sum_min_pred_eq_hillarRheaMinIdx {r : ℕ} (e : Fin r → ℕ) (k : Fin r) :
    ∑ l : Fin r, min (e k - 1) (e l) =
      (∑ l ∈ Finset.univ.filter (fun l : Fin r ↦ e l < e k), e l) +
        (e k - 1) * (r + 1 - hillarRheaMinIdx e k) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin r ↦ e l < e k)]
  congr 1
  · exact Finset.sum_congr rfl fun l hl ↦ min_eq_right (by
      have := (Finset.mem_filter.mp hl).2; omega)
  · rw [Finset.sum_congr rfl fun l hl ↦ min_eq_left (by
        have := not_lt.mp (Finset.mem_filter.mp hl).2; omega),
      Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [add_one_sub_hillarRheaMinIdx_eq_card_filter_le]
    congr 1; ext l; simp [not_lt]

private lemma sum_filter_lt_eq_sum_mul_sub_hillarRheaMaxIdx {r : ℕ} (e w : Fin r → ℕ) :
    (∑ k : Fin r, ∑ l ∈ Finset.univ.filter (fun l : Fin r ↦ e l < e k), w l) =
      ∑ j : Fin r, w j * (r - hillarRheaMaxIdx e j) := by
  calc (∑ k : Fin r, ∑ l ∈ Finset.univ.filter (fun l : Fin r ↦ e l < e k), w l)
      = ∑ k : Fin r, ∑ l : Fin r, if e l < e k then w l else 0 :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_filter _ _
    _ = ∑ j : Fin r, ∑ k : Fin r, if e j < e k then w j else 0 := Finset.sum_comm
    _ = ∑ j : Fin r, (Finset.univ.filter (fun k : Fin r ↦ e j < e k)).card * w j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ = ∑ j : Fin r, w j * (r - hillarRheaMaxIdx e j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← sub_hillarRheaMaxIdx_eq_card_filter_lt, mul_comm]

private lemma sum_pred_hillarRheaMinIdx_eq_sum_sub_hillarRheaMaxIdx {r : ℕ} (e : Fin r → ℕ) :
    ∑ k : Fin r, (hillarRheaMinIdx e k - 1) = ∑ k : Fin r, (r - hillarRheaMaxIdx e k) := by
  have h1 := sum_filter_lt_eq_sum_mul_sub_hillarRheaMaxIdx e (fun _ ↦ 1)
  simpa [hillarRheaMinIdx_def] using h1

private def hillarRheaBlockRevPerm {r : ℕ} {e : Fin r → ℕ} (he : Monotone e) :
    Equiv.Perm (Fin r) :=
  let σ : Fin r → Fin r := fun k ↦
    ⟨hillarRheaMaxIdx e k + hillarRheaMinIdx e k - 2 - k.val, by
      have hck := hillarRheaMinIdx_le_of_monotone he k
      have hdr := hillarRheaMaxIdx_le e k
      have hlt := k.isLt
      omega⟩
  have hσ_eq : ∀ k : Fin r, e (σ k) = e k := fun k ↦ by
    have hc1 := one_le_hillarRheaMinIdx e k
    have hck := hillarRheaMinIdx_le_of_monotone he k
    have hkd := le_hillarRheaMaxIdx_of_monotone he k
    have hσ_val : (σ k).val = hillarRheaMaxIdx e k + hillarRheaMinIdx e k - 2 - k.val := rfl
    exact (eq_iff_hillarRheaMinIdx_le_and_le_hillarRheaMaxIdx he k (σ k)).mpr
      ⟨by rw [hσ_val]; omega, by rw [hσ_val]; omega⟩
  have hinv : Function.Involutive σ := fun k ↦ Fin.ext <| by
    have hc1 := one_le_hillarRheaMinIdx e k
    have hkd := le_hillarRheaMaxIdx_of_monotone he k
    have hd_eq : hillarRheaMaxIdx e (σ k) = hillarRheaMaxIdx e k :=
      hillarRheaMaxIdx_eq_of_eq e (hσ_eq k)
    have hc_eq : hillarRheaMinIdx e (σ k) = hillarRheaMinIdx e k :=
      hillarRheaMinIdx_eq_of_eq e (hσ_eq k)
    change hillarRheaMaxIdx e (σ k) + hillarRheaMinIdx e (σ k) - 2 -
      (hillarRheaMaxIdx e k + hillarRheaMinIdx e k - 2 - k.val) = k.val
    rw [hd_eq, hc_eq]
    omega
  { toFun := σ, invFun := σ, left_inv := hinv, right_inv := hinv }

private lemma prod_pow_sub_rev_eq_prod_pow_hillarRheaMaxIdx {r : ℕ} (p : ℕ) {e : Fin r → ℕ}
    (he : Monotone e) :
    (∏ k : Fin r, (p ^ (r + 1 - hillarRheaMinIdx e k) - p ^ (k.rev).val)) =
      ∏ k : Fin r, (p ^ hillarRheaMaxIdx e k - p ^ k.val) := by
  have hL_term (k : Fin r) :
      p ^ (r + 1 - hillarRheaMinIdx e k) - p ^ (k.rev).val =
        p ^ (r - hillarRheaMaxIdx e k) *
          (p ^ (hillarRheaMaxIdx e k + 1 - hillarRheaMinIdx e k) -
            p ^ (hillarRheaMaxIdx e k - 1 - k.val)) := by
    have hck := hillarRheaMinIdx_le_of_monotone he k
    have hkd := le_hillarRheaMaxIdx_of_monotone he k
    have hdr := hillarRheaMaxIdx_le e k
    rw [Nat.mul_sub_left_distrib, ← pow_add, ← pow_add, Fin.val_rev]
    congr 1 <;> congr 1 <;> omega
  have hR_term (k : Fin r) :
      p ^ hillarRheaMaxIdx e k - p ^ k.val =
        p ^ (hillarRheaMinIdx e k - 1) *
          (p ^ (hillarRheaMaxIdx e k + 1 - hillarRheaMinIdx e k) -
            p ^ (k.val + 1 - hillarRheaMinIdx e k)) := by
    have hc1 := one_le_hillarRheaMinIdx e k
    have hck := hillarRheaMinIdx_le_of_monotone he k
    have hkd := le_hillarRheaMaxIdx_of_monotone he k
    rw [Nat.mul_sub_left_distrib, ← pow_add, ← pow_add]
    congr 1 <;> congr 1 <;> omega
  simp_rw [hL_term, hR_term, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    sum_pred_hillarRheaMinIdx_eq_sum_sub_hillarRheaMaxIdx]
  congr 1
  let σ := hillarRheaBlockRevPerm he
  rw [← Equiv.prod_comp σ
    (fun k : Fin r ↦ p ^ (hillarRheaMaxIdx e k + 1 - hillarRheaMinIdx e k) -
      p ^ (k.val + 1 - hillarRheaMinIdx e k))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hc1 := one_le_hillarRheaMinIdx e k
  have hck := hillarRheaMinIdx_le_of_monotone he k
  have hkd := le_hillarRheaMaxIdx_of_monotone he k
  have hσ_val : (σ k).val = hillarRheaMaxIdx e k + hillarRheaMinIdx e k - 2 - k.val := rfl
  have hσ_eq : e (σ k) = e k :=
    (eq_iff_hillarRheaMinIdx_le_and_le_hillarRheaMaxIdx he k (σ k)).mpr
      ⟨by rw [hσ_val]; omega, by rw [hσ_val]; omega⟩
  rw [hillarRheaMaxIdx_eq_of_eq e hσ_eq, hillarRheaMinIdx_eq_of_eq e hσ_eq, hσ_val]
  congr 2
  omega

/-- **Hillar–Rhea automorphism group cardinality theorem for finite abelian $p$-groups** (Hillar
and Rhea, 2007): for any prime $p$ and any monotone positive exponent tuple
$1 \le e_0 \le e_1 \le \cdots \le e_{r-1}$ (`Monotone e`, `∀ k, 1 ≤ e k`), the automorphism
group of $M_p = \prod_{k : \mathrm{Fin}\,r} \mathbb{Z}/p^{e_k}\mathbb{Z}$ has exact cardinality
$$|\mathrm{AddAut}(M_p)| = \left(\prod_{k=0}^{r-1} (p^{d_k} - p^k)\right)
  \left(\prod_{j=0}^{r-1} p^{e_j (r - d_j)}\right)
  \left(\prod_{i=0}^{r-1} p^{(e_i - 1)(r + 1 - c_i)}\right),$$
where $d_k = \mathrm{hillarRheaMaxIdx}\,e\,k$ and $c_k = \mathrm{hillarRheaMinIdx}\,e\,k$. -/
theorem card_addAut_pi_zmod_prime_pow_hillarRhea {p r : ℕ} (hp : p.Prime) {e : Fin r → ℕ}
    (he : Monotone e) (hpos : ∀ k, 1 ≤ e k) :
    Nat.card (AddAut (∀ k : Fin r, ZMod (p ^ e k))) =
      (∏ k : Fin r, (p ^ hillarRheaMaxIdx e k - p ^ k.val)) *
        (∏ j : Fin r, p ^ (e j * (r - hillarRheaMaxIdx e j))) *
        (∏ i : Fin r, p ^ ((e i - 1) * (r + 1 - hillarRheaMinIdx e i))) := by
  let h : Fin r → ℕ := fun i ↦ e (Fin.revPerm.symm i)
  have hh : Antitone h := fun i j hij ↦ by
    simpa [h, Fin.revPerm_symm, Fin.revPerm_apply] using he (Fin.rev_le_rev.mpr hij)
  have hh_pos : ∀ i, 1 ≤ h i := fun i ↦ hpos (Fin.revPerm.symm i)
  let E := ∀ k : Fin r, ZMod (p ^ e k)
  let H := ∀ i : Fin r, ZMod (p ^ h i)
  let revEquiv : E ≃+ H :=
    (RingEquiv.piCongrLeft' (fun k : Fin r ↦ ZMod (p ^ e k)) Fin.revPerm).toAddEquiv
  have haut : Nat.card (AddAut E) =
      (∏ k : Fin r, Nat.card (nsmulKerSubgroup E (p ^ (e k - 1)))) *
        ∏ k : Fin r, (p ^ (r + 1 - hillarRheaMinIdx e k) - p ^ (k.rev).val) := by
    rw [Nat.card_congr (AddAut.congr revEquiv).toEquiv,
      show Nat.card (AddAut H) = Nat.card (H ≃+ H) from rfl,
      card_addEquiv_pi_zmod_prime_pow hp hh hh_pos,
      ← Equiv.prod_comp Fin.revPerm
        (fun i : Fin r ↦ Nat.card (nsmulKerSubgroup H (p ^ (h i - 1))) *
          (p ^ yehRankCount H p (h i) - p ^ i.val)),
      Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk : h (Fin.revPerm k) = e k := by simp [h]
      rw [hk, ← Nat.card_congr (revEquiv.nsmulKerSubgroupCongr (p ^ (e k - 1))).toEquiv]
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk : h (Fin.revPerm k) = e k := by simp [h]
      rw [hk, ← yehRankCount_congr revEquiv p (e k),
        yehRankCount_pi_zmod_prime_pow hp e (hpos k),
        ← add_one_sub_hillarRheaMinIdx_eq_card_filter_le, Fin.revPerm_apply]
  have hker_prod :
      (∏ k : Fin r, Nat.card (nsmulKerSubgroup E (p ^ (e k - 1)))) =
        (∏ j : Fin r, p ^ (e j * (r - hillarRheaMaxIdx e j))) *
          (∏ i : Fin r, p ^ ((e i - 1) * (r + 1 - hillarRheaMinIdx e i))) := by
    simp_rw [E, card_nsmulKerSubgroup_pi_zmod_prime_pow hp e, sum_min_pred_eq_hillarRheaMinIdx,
      pow_add, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      sum_filter_lt_eq_sum_mul_sub_hillarRheaMaxIdx]
  rw [haut, hker_prod, prod_pow_sub_rev_eq_prod_pow_hillarRheaMaxIdx p he]
  ring

/-- **Homocyclic prime-power specialization**: for prime $p$, rank $r \in \mathbb{N}$, and exponent
$a \ge 1$,
$$|\mathrm{AddAut}((\mathbb{Z}/p^a\mathbb{Z})^r)| =
  \left(\prod_{k=0}^{r-1} (p^r - p^k)\right) p^{(a - 1) r^2}.$$ -/
theorem card_addAut_fin_pi_zmod_prime_pow {p r a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    Nat.card (AddAut (Fin r → ZMod (p ^ a))) =
      (∏ k : Fin r, (p ^ r - p ^ k.val)) * p ^ ((a - 1) * r ^ 2) := by
  rw [card_addAut_pi_zmod_prime_pow_hillarRhea hp monotone_const (fun _ ↦ ha)]
  simp only [hillarRheaMaxIdx_const, hillarRheaMinIdx_const, Nat.sub_self, mul_zero, pow_zero,
    Finset.prod_const_one, mul_one, Nat.add_sub_cancel, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul]
  congr 2
  ring

/-- **Elementary abelian $p$-group specialization** ($|\mathrm{GL}_r(\mathbb{F}_p)|$): for prime $p$
and rank $r \in \mathbb{N}$,
$$|\mathrm{AddAut}((\mathbb{Z}/p\mathbb{Z})^r)| = \prod_{k=0}^{r-1} (p^r - p^k).$$ -/
theorem card_addAut_fin_pi_zmod_prime {p r : ℕ} (hp : p.Prime) :
    Nat.card (AddAut (Fin r → ZMod p)) = ∏ k : Fin r, (p ^ r - p ^ k.val) := by
  have heq : (Fin r → ZMod p) ≃+ (Fin r → ZMod (p ^ 1)) :=
    AddEquiv.piCongrRight fun _ ↦ (ZMod.ringEquivCongr (pow_one p).symm).toAddEquiv
  rw [Nat.card_congr (AddAut.congr heq).toEquiv, card_addAut_fin_pi_zmod_prime_pow hp le_rfl]
  simp

end HillarRheaPGroup

end AddCommGroup

/-! ### 3. Coprime `Pi` splitting, primary-component factorization, and concrete evaluations -/

namespace AddAut

/-- **Multiplicativity of additive automorphism group cardinality across pairwise-coprime finite
products**: if a finite family of additive groups $(B_i)_{i \in \iota}$ satisfies
$\gcd(|B_i|, |B_j|) = 1$ for $i \neq j$, then
$|\mathrm{AddAut}(\prod_i B_i)| = \prod_i |\mathrm{AddAut}(B_i)|$. -/
theorem card_pi_of_pairwise_coprime {ι : Type*} [Fintype ι] (B : ι → Type*)
    [∀ i, AddGroup (B i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (B i)) (Nat.card (B j))) :
    Nat.card (AddAut (∀ i, B i)) = ∏ i, Nat.card (AddAut (B i)) := by
  classical
  have hfinset : ∀ s : Finset ι,
      Nat.card (AddAut (∀ i : s, B i.val)) = ∏ i ∈ s, Nat.card (AddAut (B i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : Unique (AddAut (∀ i : (∅ : Finset ι), B i.val)) :=
        { default := AddEquiv.refl _
          uniq := fun e ↦ AddEquiv.ext fun f ↦ funext fun ⟨_, hi⟩ ↦ nomatch hi }
      rw [Nat.card_unique, Finset.prod_empty]
    | @insert a s ha ih =>
      let split : (∀ i : (insert a s : Finset ι), B i.val) ≃+ B a × (∀ i : s, B i.val) :=
        { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
            fun j ↦ f ⟨j.val, Finset.mem_insert_of_mem j.property⟩)
          invFun := fun p i ↦
            if hi : i.val = a then cast (congrArg B hi.symm) p.1
            else p.2 ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left hi⟩
          left_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by
            dsimp only
            split_ifs with hia
            · subst hia; rfl
            · rfl
          right_inv := fun ⟨x, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by
            have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
            simp [hja])
          map_add' := fun _ _ ↦ rfl }
      have hcop_as : Nat.Coprime (Nat.card (B a)) (Nat.card (∀ i : s, B i.val)) := by
        rw [Nat.card_pi]
        exact Nat.Coprime.prod_right fun j _ ↦ hcop (fun h ↦ ha (h ▸ j.property))
      rw [Nat.card_congr (AddAut.congr split).toEquiv, AddAut.card_prod_of_coprime hcop_as, ih,
        Finset.prod_insert ha]
  let full : (∀ i : ι, B i) ≃+ (∀ i : (Finset.univ : Finset ι), B i.val) :=
    { toFun := fun f i ↦ f i.val
      invFun := fun g i ↦ g ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  rw [Nat.card_congr (AddAut.congr full).toEquiv, hfinset Finset.univ]

end AddAut

namespace AddCommGroup

/-- **Primary-component factorization of the automorphism group order**: for every finite additive
abelian group $M$,
$$|\mathrm{AddAut}(M)| = \prod_{p \in \mathcal{P}(|M|)} |\mathrm{AddAut}(M_{(p)})|,$$
where $\mathcal{P}(|M|)$ is `(Nat.card M).primeFactors` and $M_{(p)}$ is
`AddCommGroup.primaryComponent M p`. -/
theorem card_addAut_eq_prod_primaryComponent (M : Type*) [AddCommGroup M] [Finite M] :
    Nat.card (AddAut M) =
      ∏ p ∈ (Nat.card M).primeFactors, Nat.card (AddAut (primaryComponent M p)) := by
  let decomp := TauCeti.AddCommGroup.primaryDecomposition M
  rw [Nat.card_congr (AddAut.congr decomp.symm).toEquiv, AddAut.card_pi_of_pairwise_coprime
    (fun p : (Nat.card M).primeFactors ↦ primaryComponent M p.val)]
  · exact Finset.prod_coe_sort (Nat.card M).primeFactors fun p ↦
      Nat.card (AddAut (primaryComponent M p))
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hq' := Nat.prime_of_mem_primeFactors hq
    rw [TauCeti.AddCommGroup.natCard_primaryComponent M hp',
      TauCeti.AddCommGroup.natCard_primaryComponent M hq']
    exact ((Nat.coprime_primes hp' hq').mpr (by simpa using hpq)).pow _ _

private def zmodProdPiFinTwoEquiv (p a b : ℕ) :
    (ZMod (p ^ a) × ZMod (p ^ b)) ≃+ ∀ k : Fin 2, ZMod (p ^ (![a, b] k)) where
  toFun x k := match k with | ⟨0, _⟩ => x.1 | ⟨1, _⟩ => x.2
  invFun f := (f 0, f 1)
  left_inv _ := rfl
  right_inv _ := funext fun k ↦ match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  map_add' _ _ := funext fun k ↦ match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- Concrete homocyclic evaluation: $|\mathrm{AddAut}(\mathbb{Z}/3\mathbb{Z} \times
\mathbb{Z}/3\mathbb{Z})| = (3^2 - 1)(3^2 - 3) = 48$. -/
theorem card_addAut_zmod_three_prod_zmod_three :
    Nat.card (AddAut (ZMod 3 × ZMod 3)) = 48 := by
  have he : Monotone (![1, 1] : Fin 2 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hpos : ∀ k : Fin 2, 1 ≤ (![1, 1] : Fin 2 → ℕ) k :=
    fun k ↦ by fin_cases k <;> decide
  change Nat.card (AddAut (ZMod (3 ^ 1) × ZMod (3 ^ 1))) = 48
  rw [Nat.card_congr (AddAut.congr (zmodProdPiFinTwoEquiv 3 1 1)).toEquiv,
    card_addAut_pi_zmod_prime_pow_hillarRhea (by decide : Nat.Prime 3) he hpos]
  decide

/-- Concrete mixed-exponent evaluation: $|\mathrm{AddAut}(\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/4\mathbb{Z})| = (2^1 - 1)(2^2 - 2) \cdot 2^{1 \cdot 1} \cdot 2^{1 \cdot 1} = 8$. -/
theorem card_addAut_zmod_two_prod_zmod_four :
    Nat.card (AddAut (ZMod 2 × ZMod 4)) = 8 := by
  have he : Monotone (![1, 2] : Fin 2 → ℕ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hpos : ∀ k : Fin 2, 1 ≤ (![1, 2] : Fin 2 → ℕ) k :=
    fun k ↦ by fin_cases k <;> decide
  change Nat.card (AddAut (ZMod (2 ^ 1) × ZMod (2 ^ 2))) = 8
  rw [Nat.card_congr (AddAut.congr (zmodProdPiFinTwoEquiv 2 1 2)).toEquiv,
    card_addAut_pi_zmod_prime_pow_hillarRhea Nat.prime_two he hpos]
  decide

/-- Concrete composite multi-prime evaluation: $|\mathrm{AddAut}(\mathbb{Z}/6\mathbb{Z} \times
\mathbb{Z}/6\mathbb{Z})| = 6 \cdot 48 = 288$. -/
theorem card_addAut_zmod_six_prod_zmod_six :
    Nat.card (AddAut (ZMod 6 × ZMod 6)) = 288 := by
  let crt : ZMod 6 ≃+ ZMod 2 × ZMod 3 :=
    (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).toAddEquiv
  let swap :
      (ZMod 2 × ZMod 3) × (ZMod 2 × ZMod 3) ≃+ (ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3) :=
    { toFun := fun x ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2))
      invFun := fun y ↦ ((y.1.1, y.2.1), (y.1.2, y.2.2))
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hcop : Nat.Coprime (Nat.card (ZMod 2 × ZMod 2)) (Nat.card (ZMod 3 × ZMod 3)) := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    decide
  rw [Nat.card_congr (AddAut.congr ((crt.prodCongr crt).trans swap)).toEquiv,
    AddAut.card_prod_of_coprime hcop, card_addAut_zmod_two_prod_zmod_two,
    card_addAut_zmod_three_prod_zmod_three]

end AddCommGroup

end
