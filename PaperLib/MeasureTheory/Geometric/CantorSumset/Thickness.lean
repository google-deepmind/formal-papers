module

public import PaperLib.MeasureTheory.Geometric.CantorSumset.Defs

/-!
# Newhouse Thickness and $\Lambda$-Scale Sumset Intervals

This module formalizes canonical Newhouse gap-bridge thickness for subsets of $\mathbb{R}$,
monotone bi-Lipschitz thickness transfer on central Cantor branch restrictions, the $\Lambda$-scale
finite-cutoff sumset interval theorem (`PaperLib.MeasureTheory.sumset_eq_Icc_of_hasThickness`),
Newhouse's gap lemma (`PaperLib.MeasureTheory.newhouse_gap_lemma`), and thickness
witnesses/sharpness examples on `cantorSet` and `PaperLib.MeasureTheory.centralCantorSet`.

## Main declarations

- `PaperLib.MeasureTheory.IsBoundedGap`, `PaperLib.MeasureTheory.HasThickness`: bounded gaps and
  Newhouse thickness.
- `PaperLib.MeasureTheory.hasThickness_Icc`,
  `PaperLib.MeasureTheory.hasThickness_centralCantorSet`,
  `PaperLib.MeasureTheory.hasThickness_cantorSet`,
  `PaperLib.MeasureTheory.not_hasThickness_cantorSet_two`,
  `PaperLib.MeasureTheory.not_hasThickness_two_points`: standard witnesses and sharpness
  counterexamples.
- `PaperLib.MeasureTheory.hasThickness_image_of_strictMonoOn`,
  `PaperLib.MeasureTheory.hasThickness_image_of_strictAntiOn`: monotone bi-Lipschitz thickness
  transfer on central Cantor branch sets.
- `PaperLib.MeasureTheory.sumset_eq_Icc_of_hasThickness`: $\Lambda$-scale sumset interval theorem.
- `PaperLib.MeasureTheory.newhouse_gap_lemma`: Newhouse's gap lemma for two thick compact sets.

## References

* Aritro Pathak, *Open intervals in sums and products of Cantor sets*, arXiv:2307.08135 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MeasureTheory

open Set Filter

section NewhouseThicknessDefs

/-- A pair $(u, v)$ is a bounded gap of $K \subseteq \mathbb{R}$ if $u < v$, $u, v \in K$, and
$(u, v) \cap K = \emptyset$. -/
def IsBoundedGap (K : Set ℝ) (u v : ℝ) : Prop :=
  u < v ∧ u ∈ K ∧ v ∈ K ∧ Disjoint (Set.Ioo u v) K

/-- Explicit unfolding equation for `PaperLib.MeasureTheory.IsBoundedGap`. -/
lemma isBoundedGap_def (K : Set ℝ) (u v : ℝ) :
    IsBoundedGap K u v = (u < v ∧ u ∈ K ∧ v ∈ K ∧ Disjoint (Set.Ioo u v) K) := by rfl

/-- Characterization of `PaperLib.MeasureTheory.IsBoundedGap`. -/
@[grind =]
lemma isBoundedGap_iff {K : Set ℝ} {u v : ℝ} :
    IsBoundedGap K u v ↔ u < v ∧ u ∈ K ∧ v ∈ K ∧ Disjoint (Set.Ioo u v) K := by rfl

/-- Newhouse thickness at least $\tau \ge 0$ for a set $K \subseteq \mathbb{R}$: for every
bounded gap $(u, v)$ of $K$, the left bridge from $\inf K$ (or any bounded gap $(l, r)$ with
$r \le u$ and $r - l \ge v - u$) to $u$ and the right bridge from $v$ to $\sup K$ (or any bounded
gap $(l, r)$ with $v \le l$ and $r - l \ge v - u$) both have length at least $\tau (v - u)$. -/
def HasThickness (K : Set ℝ) (τ : ℝ) : Prop :=
  0 ≤ τ ∧ ∀ u v : ℝ, IsBoundedGap K u v →
    (sInf K + τ * (v - u) ≤ u ∧
      ∀ l r : ℝ, IsBoundedGap K l r → r ≤ u → v - u ≤ r - l → r + τ * (v - u) ≤ u) ∧
    (v + τ * (v - u) ≤ sSup K ∧
      ∀ l r : ℝ, IsBoundedGap K l r → v ≤ l → v - u ≤ r - l → v + τ * (v - u) ≤ l)

/-- Explicit unfolding equation for `PaperLib.MeasureTheory.HasThickness`. -/
lemma hasThickness_def (K : Set ℝ) (τ : ℝ) :
    HasThickness K τ =
      (0 ≤ τ ∧ ∀ u v : ℝ, IsBoundedGap K u v →
        (sInf K + τ * (v - u) ≤ u ∧
          ∀ l r : ℝ, IsBoundedGap K l r → r ≤ u → v - u ≤ r - l → r + τ * (v - u) ≤ u) ∧
        (v + τ * (v - u) ≤ sSup K ∧
          ∀ l r : ℝ, IsBoundedGap K l r → v ≤ l → v - u ≤ r - l → v + τ * (v - u) ≤ l)) := by rfl

/-- Characterization of `PaperLib.MeasureTheory.HasThickness`. -/
@[grind =]
lemma hasThickness_iff {K : Set ℝ} {τ : ℝ} :
    HasThickness K τ ↔
      0 ≤ τ ∧ ∀ u v : ℝ, IsBoundedGap K u v →
        (sInf K + τ * (v - u) ≤ u ∧
          ∀ l r : ℝ, IsBoundedGap K l r → r ≤ u → v - u ≤ r - l → r + τ * (v - u) ≤ u) ∧
        (v + τ * (v - u) ≤ sSup K ∧
          ∀ l r : ℝ, IsBoundedGap K l r → v ≤ l → v - u ≤ r - l → v + τ * (v - u) ≤ l) := by
  rfl

/-- Antitonicity of `PaperLib.MeasureTheory.HasThickness` in $\tau$. -/
lemma HasThickness.mono {K : Set ℝ} {τ₁ τ₂ : ℝ} (hτ : HasThickness K τ₂)
    (h0 : 0 ≤ τ₁) (hle : τ₁ ≤ τ₂) : HasThickness K τ₁ := by
  refine ⟨h0, fun u v huv ↦ ?_⟩
  obtain ⟨⟨hL0, hL1⟩, ⟨hR0, hR1⟩⟩ := hτ.2 u v huv
  have hvul : 0 ≤ v - u := sub_nonneg.mpr huv.1.le
  have hmul : τ₁ * (v - u) ≤ τ₂ * (v - u) := mul_le_mul_of_nonneg_right hle hvul
  refine ⟨⟨by linarith, fun l r hlr hru hlen ↦ by linarith [hL1 l r hlr hru hlen]⟩,
    ⟨by linarith, fun l r hlr hvl hlen ↦ by linarith [hR1 l r hlr hvl hlen]⟩⟩

/-- Every closed interval $[a, b]$ has Newhouse thickness at least $\tau$ for all $\tau \ge 0$. -/
theorem hasThickness_Icc {a b τ : ℝ} (hτ : 0 ≤ τ) :
    HasThickness (Set.Icc a b) τ := by
  refine ⟨hτ, fun u v huv ↦ False.elim ?_⟩
  let m := (u + v) / 2
  have hm : m ∈ Set.Ioo u v := ⟨by dsimp [m]; linarith [huv.1], by dsimp [m]; linarith [huv.1]⟩
  have hm_Icc : m ∈ Set.Icc a b := ⟨huv.2.1.1.trans hm.1.le, hm.2.le.trans huv.2.2.1.2⟩
  exact huv.2.2.2.notMem_of_mem_left hm hm_Icc

end NewhouseThicknessDefs

section BranchThicknessTransfer

/-- **Monotone bi-Lipschitz thickness transfer** on a branch restriction
$K = C_\alpha \cap I_{k, w_0}(\alpha)$ ($0 < \alpha < 1$): if $f$ is continuous and strictly
increasing on $I_{k, w_0}(\alpha)$ with $c_1 (y - x) \le f(y) - f(x) \le c_2 (y - x)$ for
$x \le y$ in $I_{k, w_0}(\alpha)$ ($0 < c_1 \le c_2$), then $f(K)$ has Newhouse thickness at
least $\frac{c_1}{c_2} \cdot \frac{1 - \alpha}{2 \alpha}$. -/
theorem hasThickness_image_of_strictMonoOn {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {k : ℕ} (w₀ : Fin k → Bool) {f : ℝ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hmono : StrictMonoOn f
      (Set.Icc (centralBranchLeft α k w₀) (centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k)))
    (hlip : ∀ x y, x ∈ Set.Icc (centralBranchLeft α k w₀)
        (centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k) →
      y ∈ Set.Icc (centralBranchLeft α k w₀)
        (centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k) →
      x ≤ y → c₁ * (y - x) ≤ f y - f x ∧ f y - f x ≤ c₂ * (y - x)) :
    HasThickness (f '' (centralCantorSet α ∩
        Set.Icc (centralBranchLeft α k w₀) (centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k)))
      ((c₁ / c₂) * ((1 - α) / (2 * α))) := by
  let I₀ := Set.Icc (centralBranchLeft α k w₀) (centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k)
  let K := centralCantorSet α ∩ I₀
  obtain ⟨hsInf_K, hsSup_K, hbd, hsep⟩ := centralCantorSet_inter_branch_gap_sep h0 h1 w₀
  have hK_ne : K.Nonempty := ⟨centralBranchLeft α k w₀,
    ⟨(centralBranchLeft_mem_centralCantorSet h0.le h1.le k w₀).1,
      left_mem_Icc.mpr (by linarith [pow_nonneg (by linarith : 0 ≤ (1 - α) / 2) k])⟩⟩
  have ha_mem : centralBranchLeft α k w₀ ∈ K :=
    ⟨(centralBranchLeft_mem_centralCantorSet h0.le h1.le k w₀).1,
      left_mem_Icc.mpr (by linarith [pow_nonneg (by linarith : 0 ≤ (1 - α) / 2) k])⟩
  have hb_mem : centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k ∈ K :=
    ⟨(centralBranchLeft_mem_centralCantorSet h0.le h1.le k w₀).2,
      right_mem_Icc.mpr (by linarith [pow_nonneg (by linarith : 0 ≤ (1 - α) / 2) k])⟩
  have hsInf_img : sInf (f '' K) = f (sInf K) := by
    rw [hsInf_K]
    refine le_antisymm (csInf_le ⟨f (centralBranchLeft α k w₀), ?_⟩
      (mem_image_of_mem f ha_mem)) (le_csInf (hK_ne.image f) ?_)
    · rintro y ⟨x, hx, rfl⟩
      exact hmono.monotoneOn (ha_mem.2) hx.2 hx.2.1
    · rintro y ⟨x, hx, rfl⟩
      exact hmono.monotoneOn (ha_mem.2) hx.2 hx.2.1
  have hsSup_img : sSup (f '' K) = f (sSup K) := by
    rw [hsSup_K]
    refine le_antisymm (csSup_le (hK_ne.image f) ?_)
      (le_csSup ⟨f (centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k), ?_⟩
        (mem_image_of_mem f hb_mem))
    · rintro y ⟨x, hx, rfl⟩
      exact hmono.monotoneOn hx.2 (hb_mem.2) hx.2.2
    · rintro y ⟨x, hx, rfl⟩
      exact hmono.monotoneOn hx.2 (hb_mem.2) hx.2.2
  have h1_sub : 0 ≤ 1 - α := by linarith
  have hc2_pos : 0 < c₂ := hc₁.trans_le hc₂
  have hτ_nn : 0 ≤ (c₁ / c₂) * ((1 - α) / (2 * α)) := by positivity
  have hpreimage_gap : ∀ U V : ℝ, IsBoundedGap (f '' K) U V →
      ∃ u v : ℝ, u ∈ K ∧ v ∈ K ∧ f u = U ∧ f v = V ∧ IsBoundedGap K u v := by
    intro U V ⟨hUV, ⟨u, hu, hu_eq⟩, ⟨v, hv, hv_eq⟩, hdisj⟩
    subst hu_eq hv_eq
    have huv : u < v := hmono.lt_iff_lt hu.2 hv.2 |>.mp hUV
    refine ⟨u, v, hu, hv, rfl, rfl, huv, hu, hv, ?_⟩
    rw [Set.disjoint_left]
    intro z hz_Ioo hz_K
    exact hdisj.notMem_of_mem_left
      ⟨hmono hu.2 hz_K.2 hz_Ioo.1, hmono hz_K.2 hv.2 hz_Ioo.2⟩
      (mem_image_of_mem f hz_K)
  refine ⟨hτ_nn, fun U V hUV ↦ ?_⟩
  obtain ⟨u, v, hu, hv, rfl, rfl, huv, _, _, hdisj⟩ := hpreimage_gap U V hUV
  obtain ⟨hL_bd, hR_bd⟩ := hbd u v huv hu hv hdisj
  have h_upper : f v - f u ≤ c₂ * (v - u) := (hlip u v hu.2 hv.2 huv.le).2
  have hτ0_nn : 0 ≤ (1 - α) / (2 * α) := by positivity
  have h_sInf_le : sInf K ≤ u := by rw [hsInf_K]; exact hu.2.1
  have h_le_sSup : v ≤ sSup K := by rw [hsSup_K]; exact hv.2.2
  have h_sInf_I₀ : sInf K ∈ I₀ := by rw [hsInf_K]; exact ha_mem.2
  have h_sSup_I₀ : sSup K ∈ I₀ := by rw [hsSup_K]; exact hb_mem.2
  have hL0 : sInf (f '' K) + ((c₁ / c₂) * ((1 - α) / (2 * α))) * (f v - f u) ≤ f u := by
    rw [hsInf_img]
    have hlow := (hlip (sInf K) u h_sInf_I₀ hu.2 h_sInf_le).1
    have hmul : (c₁ / c₂) * ((1 - α) / (2 * α)) * (f v - f u) ≤
        c₁ * (((1 - α) / (2 * α)) * (v - u)) := by
      calc (c₁ / c₂) * ((1 - α) / (2 * α)) * (f v - f u)
          ≤ (c₁ / c₂) * ((1 - α) / (2 * α)) * (c₂ * (v - u)) :=
            mul_le_mul_of_nonneg_left h_upper (by positivity)
        _ = c₁ * (((1 - α) / (2 * α)) * (v - u)) := by field_simp [hc2_pos.ne']
    linarith [mul_le_mul_of_nonneg_left hL_bd hc₁.le]
  have hR0 : f v + ((c₁ / c₂) * ((1 - α) / (2 * α))) * (f v - f u) ≤ sSup (f '' K) := by
    rw [hsSup_img]
    have hlow := (hlip v (sSup K) hv.2 h_sSup_I₀ h_le_sSup).1
    have hmul : (c₁ / c₂) * ((1 - α) / (2 * α)) * (f v - f u) ≤
        c₁ * (((1 - α) / (2 * α)) * (v - u)) := by
      calc (c₁ / c₂) * ((1 - α) / (2 * α)) * (f v - f u)
          ≤ (c₁ / c₂) * ((1 - α) / (2 * α)) * (c₂ * (v - u)) :=
            mul_le_mul_of_nonneg_left h_upper (by positivity)
        _ = c₁ * (((1 - α) / (2 * α)) * (v - u)) := by field_simp [hc2_pos.ne']
    linarith [mul_le_mul_of_nonneg_left hR_bd hc₁.le]
  refine ⟨⟨hL0, fun L R hLR hRu hlen ↦ ?_⟩, ⟨hR0, fun L R hLR hvL hlen ↦ ?_⟩⟩
  · obtain ⟨l, r, hl, hr, rfl, rfl, hlr, _, _, hdj_lr⟩ := hpreimage_gap L R hLR
    have hru : r ≤ u := (hmono.le_iff_le hr.2 hu.2).mp hRu
    have hsep_lr := hsep l r u v hlr hl hr hdj_lr huv hu hv hdisj hru
    have hlow := (hlip r u hr.2 hu.2 hru).1
    have h_lr_upper : f r - f l ≤ c₂ * (r - l) := (hlip l r hl.2 hr.2 hlr.le).2
    have h_min : (f v - f u) / c₂ ≤ min (r - l) (v - u) :=
      le_min ((div_le_iff₀ hc2_pos).mpr (by linarith)) ((div_le_iff₀ hc2_pos).mpr (by linarith))
    have hmul : (c₁ / c₂) * ((1 - α) / (2 * α)) * (f v - f u) ≤
        c₁ * (((1 - α) / (2 * α)) * min (r - l) (v - u)) := by
      calc (c₁ / c₂) * ((1 - α) / (2 * α)) * (f v - f u)
          = c₁ * (((1 - α) / (2 * α)) * ((f v - f u) / c₂)) := by ring
        _ ≤ c₁ * (((1 - α) / (2 * α)) * min (r - l) (v - u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_min hτ0_nn) hc₁.le
    linarith [mul_le_mul_of_nonneg_left hsep_lr hc₁.le]
  · obtain ⟨l, r, hl, hr, rfl, rfl, hlr, _, _, hdj_lr⟩ := hpreimage_gap L R hLR
    have hvl : v ≤ l := (hmono.le_iff_le hv.2 hl.2).mp hvL
    have hsep_vl := hsep u v l r huv hu hv hdisj hlr hl hr hdj_lr hvl
    have hlow := (hlip v l hv.2 hl.2 hvl).1
    have h_lr_upper : f r - f l ≤ c₂ * (r - l) := (hlip l r hl.2 hr.2 hlr.le).2
    have h_min : (f v - f u) / c₂ ≤ min (v - u) (r - l) :=
      le_min ((div_le_iff₀ hc2_pos).mpr (by linarith)) ((div_le_iff₀ hc2_pos).mpr (by linarith))
    have hmul : (c₁ / c₂) * ((1 - α) / (2 * α)) * (f v - f u) ≤
        c₁ * (((1 - α) / (2 * α)) * min (v - u) (r - l)) := by
      calc (c₁ / c₂) * ((1 - α) / (2 * α)) * (f v - f u)
          = c₁ * (((1 - α) / (2 * α)) * ((f v - f u) / c₂)) := by ring
        _ ≤ c₁ * (((1 - α) / (2 * α)) * min (v - u) (r - l)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_min hτ0_nn) hc₁.le
    linarith [mul_le_mul_of_nonneg_left hsep_vl hc₁.le]

/-- **Negation invariance of Newhouse thickness** (`(-1) * ·` reverses gaps and bridges). -/
lemma hasThickness_neg {K : Set ℝ} {τ : ℝ} (hne : K.Nonempty) (hbdd_b : BddBelow K)
    (hbdd_a : BddAbove K) (hK : HasThickness K τ) :
    HasThickness (Neg.neg '' K) τ := by
  have hsInf_neg : sInf (Neg.neg '' K) = -sSup K := by
    refine le_antisymm ?_ ?_
    · rw [le_neg]
      refine csSup_le hne fun x hx ↦ ?_
      rw [le_neg]
      exact csInf_le ⟨-sSup K, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (le_csSup hbdd_a hy)⟩
        (mem_image_of_mem Neg.neg hx)
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact neg_le_neg (le_csSup hbdd_a hx)
  have hsSup_neg : sSup (Neg.neg '' K) = -sInf K := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact neg_le_neg (csInf_le hbdd_b hx)
    · rw [neg_le]
      refine le_csInf hne fun x hx ↦ ?_
      rw [neg_le]
      exact le_csSup ⟨-sInf K, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (csInf_le hbdd_b hy)⟩
        (mem_image_of_mem Neg.neg hx)
  refine ⟨hK.1, fun u v huv ↦ ?_⟩
  obtain ⟨huv_lt, ⟨u₀, hu₀, hu_eq⟩, ⟨v₀, hv₀, hv_eq⟩, hdisj⟩ := huv
  subst hu_eq hv_eq
  have hvu : v₀ < u₀ := by linarith
  have hgap : IsBoundedGap K v₀ u₀ := ⟨hvu, hv₀, hu₀, by
    rw [Set.disjoint_left]
    intro z hz_Ioo hz_K
    exact hdisj.notMem_of_mem_left ⟨by linarith [hz_Ioo.2], by linarith [hz_Ioo.1]⟩
      (mem_image_of_mem _ hz_K)⟩
  obtain ⟨⟨hL0, hL1⟩, ⟨hR0, hR1⟩⟩ := hK.2 v₀ u₀ hgap
  rw [hsInf_neg, hsSup_neg]
  refine ⟨⟨by linarith, fun l r hlr hru hlen ↦ ?_⟩,
    ⟨by linarith, fun l r hlr hvl hlen ↦ ?_⟩⟩
  · obtain ⟨hlr_lt, ⟨l₀, hl₀, hl_eq⟩, ⟨r₀, hr₀, hr_eq⟩, hdj_lr⟩ := hlr
    subst hl_eq hr_eq
    have hgap_lr : IsBoundedGap K r₀ l₀ := ⟨by linarith, hr₀, hl₀, by
      rw [Set.disjoint_left]
      intro z hz_Ioo hz_K
      exact hdj_lr.notMem_of_mem_left ⟨by linarith [hz_Ioo.2], by linarith [hz_Ioo.1]⟩
        (mem_image_of_mem _ hz_K)⟩
    have hu₀r₀ : u₀ ≤ r₀ := by linarith
    have hlen' : u₀ - v₀ ≤ l₀ - r₀ := by linarith
    linarith [hR1 r₀ l₀ hgap_lr hu₀r₀ hlen']
  · obtain ⟨hlr_lt, ⟨l₀, hl₀, hl_eq⟩, ⟨r₀, hr₀, hr_eq⟩, hdj_lr⟩ := hlr
    subst hl_eq hr_eq
    have hgap_lr : IsBoundedGap K r₀ l₀ := ⟨by linarith, hr₀, hl₀, by
      rw [Set.disjoint_left]
      intro z hz_Ioo hz_K
      exact hdj_lr.notMem_of_mem_left ⟨by linarith [hz_Ioo.2], by linarith [hz_Ioo.1]⟩
        (mem_image_of_mem _ hz_K)⟩
    have hl₀v₀ : l₀ ≤ v₀ := by linarith
    have hlen' : u₀ - v₀ ≤ l₀ - r₀ := by linarith
    linarith [hL1 r₀ l₀ hgap_lr hl₀v₀ hlen']

/-- **Antitone bi-Lipschitz thickness transfer** on a branch restriction
$K = C_\alpha \cap I_{k, w_0}(\alpha)$ ($0 < \alpha < 1$). -/
theorem hasThickness_image_of_strictAntiOn {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {k : ℕ} (w₀ : Fin k → Bool) {f : ℝ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hanti : StrictAntiOn f
      (Set.Icc (centralBranchLeft α k w₀) (centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k)))
    (hlip : ∀ x y, x ∈ Set.Icc (centralBranchLeft α k w₀)
        (centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k) →
      y ∈ Set.Icc (centralBranchLeft α k w₀)
        (centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k) →
      x ≤ y → c₁ * (y - x) ≤ f x - f y ∧ f x - f y ≤ c₂ * (y - x)) :
    HasThickness (f '' (centralCantorSet α ∩
        Set.Icc (centralBranchLeft α k w₀) (centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k)))
      ((c₁ / c₂) * ((1 - α) / (2 * α))) := by
  let I₀ := Set.Icc (centralBranchLeft α k w₀) (centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k)
  let K := centralCantorSet α ∩ I₀
  have hneg_mono : StrictMonoOn (fun x ↦ -f x) I₀ :=
    fun x hx y hy hxy ↦ neg_lt_neg (hanti hx hy hxy)
  have hneg_lip : ∀ x y, x ∈ I₀ → y ∈ I₀ → x ≤ y →
      c₁ * (y - x) ≤ (-f y) - (-f x) ∧ (-f y) - (-f x) ≤ c₂ * (y - x) := by
    intro x y hx hy hxy
    simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using hlip x y hx hy hxy
  have hneg_thick := hasThickness_image_of_strictMonoOn h0 h1 w₀ hc₁ hc₂ hneg_mono hneg_lip
  have hK_ne : K.Nonempty := ⟨centralBranchLeft α k w₀,
    ⟨(centralBranchLeft_mem_centralCantorSet h0.le h1.le k w₀).1,
      left_mem_Icc.mpr (by linarith [pow_nonneg (by linarith : 0 ≤ (1 - α) / 2) k])⟩⟩
  have hbdd : BddBelow ((fun x ↦ -f x) '' K) := by
    refine ⟨-f (centralBranchLeft α k w₀), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg ((hanti.antitoneOn) (left_mem_Icc.mpr
      (by linarith [pow_nonneg (by linarith : 0 ≤ (1 - α) / 2) k])) hx.2 hx.2.1)
  have hbdd_a : BddAbove ((fun x ↦ -f x) '' K) := by
    refine ⟨-f (centralBranchLeft α k w₀ + ((1 - α) / 2) ^ k), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg ((hanti.antitoneOn) hx.2 (right_mem_Icc.mpr
      (by linarith [pow_nonneg (by linarith : 0 ≤ (1 - α) / 2) k])) hx.2.2)
  have hfinal := hasThickness_neg (hK_ne.image _) hbdd hbdd_a hneg_thick
  have himg_eq : Neg.neg '' ((fun x ↦ -f x) '' K) = f '' K := by
    ext y; simp
  rwa [himg_eq] at hfinal

end BranchThicknessTransfer

section ThicknessWitnesses

/-- Every central Cantor set $C_\alpha$ ($0 < \alpha < 1$) has Newhouse thickness at least
$\frac{1 - \alpha}{2 \alpha}$. -/
theorem hasThickness_centralCantorSet {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    HasThickness (centralCantorSet α) ((1 - α) / (2 * α)) := by
  have h := hasThickness_image_of_strictMonoOn h0 h1 (k := 0) (fun _ ↦ false)
    (f := id) (c₁ := 1) (c₂ := 1) zero_lt_one le_rfl
    (fun _ _ _ _ hxy ↦ hxy) (fun x y _ _ hxy ↦ ⟨by dsimp; linarith, by dsimp; linarith⟩)
  have heq : (id : ℝ → ℝ) '' (centralCantorSet α ∩
      Set.Icc (centralBranchLeft α 0 (fun _ ↦ false))
        (centralBranchLeft α 0 (fun _ ↦ false) + ((1 - α) / 2) ^ 0)) = centralCantorSet α := by
    simp only [image_id, centralBranchLeft_zero, pow_zero, zero_add]
    exact inter_eq_left.mpr (centralCantorSet_subset_unitInterval h0.le h1.le)
  rwa [heq, div_self one_ne_zero, one_mul] at h

/-- Positive witness: Mathlib's classical ternary Cantor set `cantorSet` has Newhouse thickness
at least $1$. -/
theorem hasThickness_cantorSet : HasThickness cantorSet 1 := by
  rw [← centralCantorSet_one_third_eq]
  have h := hasThickness_centralCantorSet (α := 1 / 3) (by norm_num) (by norm_num)
  rwa [show ((1 - (1 / 3 : ℝ)) / (2 * (1 / 3))) = 1 by norm_num] at h

/-- Sharpness witness: Mathlib's classical ternary Cantor set `cantorSet` does not have Newhouse
thickness at least $2$. -/
theorem not_hasThickness_cantorSet_two : ¬ HasThickness cantorSet 2 := by
  intro h
  have hgap : IsBoundedGap cantorSet (1 / 3) (2 / 3) := by
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · rw [← centralCantorSet_one_third_eq]
      have hmem := (centralBranchLeft_mem_centralCantorSet (α := 1 / 3) (by norm_num) (by norm_num)
        1 (fun _ ↦ false)).2
      rwa [show centralBranchLeft (1 / 3) 1 (fun _ ↦ false) + ((1 - (1 / 3 : ℝ)) / 2) ^ 1 =
        (1 / 3 : ℝ) by simp; norm_num] at hmem
    · rw [← centralCantorSet_one_third_eq]
      have hmem := one_add_div_two_mem_centralCantorSet (α := 1 / 3) (by norm_num) (by norm_num)
      rwa [show (1 + (1 / 3 : ℝ)) / 2 = 2 / 3 by norm_num] at hmem
    · rw [Set.disjoint_left]
      intro x hx_Ioo hx_c
      have hx_pre := (mem_iInter.mp hx_c) 1
      rw [preCantorSet_succ, preCantorSet_zero] at hx_pre
      rcases hx_pre with ⟨y, ⟨hy0, hy1⟩, hy_eq⟩ | ⟨y, ⟨hy0, hy1⟩, hy_eq⟩
      · linarith [hx_Ioo.1]
      · linarith [hx_Ioo.2]
  have hsInf : sInf cantorSet = 0 := by
    refine le_antisymm (csInf_le ⟨0, fun x hx ↦ (cantorSet_subset_unitInterval hx).1⟩
      zero_mem_cantorSet) (le_csInf ⟨0, zero_mem_cantorSet⟩ fun x hx ↦
        (cantorSet_subset_unitInterval hx).1)
  have hL := (h.2 (1 / 3) (2 / 3) hgap).1.1
  rw [hsInf] at hL
  norm_num at hL

/-- Sharpness witness: the two-point set $\{0, 1\}$ has no positive Newhouse thickness. -/
theorem not_hasThickness_two_points {τ : ℝ} (hτ : 0 < τ) : ¬ HasThickness ({0, 1} : Set ℝ) τ := by
  intro h
  have hgap : IsBoundedGap ({0, 1} : Set ℝ) 0 1 := by
    refine ⟨zero_lt_one, by simp, by simp, ?_⟩
    rw [Set.disjoint_left]
    rintro x hx (rfl | rfl) <;> linarith [hx.1, hx.2]
  have hsInf : sInf ({0, 1} : Set ℝ) = 0 :=
    le_antisymm (csInf_le ⟨0, by rintro x (rfl | rfl) <;> norm_num⟩ (by simp))
      (le_csInf ⟨0, by simp⟩ (by rintro x (rfl | rfl) <;> norm_num))
  have hL := (h.2 0 1 hgap).1.1
  rw [hsInf] at hL
  linarith

end ThicknessWitnesses

section LambdaScaleSumset

private lemma finset_sum_mem_Icc {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (hab : ∀ i ∈ s, a i ≤ b i) {z : ℝ}
    (hz : z ∈ Set.Icc (∑ i ∈ s, a i) (∑ i ∈ s, b i)) :
    ∃ x : ι → ℝ, (∀ i ∈ s, x i ∈ Set.Icc (a i) (b i)) ∧ ∑ i ∈ s, x i = z := by
  classical
  rcases eq_or_lt_of_le (Finset.sum_le_sum hab) with heq | hlt
  · refine ⟨a, fun i hi ↦ left_mem_Icc.mpr (hab i hi), ?_⟩
    linarith [hz.1, hz.2]
  · have hpos : 0 < ∑ i ∈ s, (b i - a i) := by rw [Finset.sum_sub_distrib]; linarith
    let t : ℝ := (z - ∑ i ∈ s, a i) / ∑ i ∈ s, (b i - a i)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz.1) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by rw [Finset.sum_sub_distrib]; linarith [hz.2])
    refine ⟨fun i ↦ (1 - t) * a i + t * b i, fun i hi ↦ ?_, ?_⟩
    · constructor <;> nlinarith [hab i hi]
    · simp_rw [← smul_eq_mul, Finset.sum_add_distrib, ← Finset.smul_sum, smul_eq_mul]
      dsimp only [t]
      field_simp [hpos.ne']
      rw [Finset.sum_sub_distrib]
      ring

private lemma exists_isBoundedGap_of_notMem {K : Set ℝ} (hcomp : IsCompact K)
    (hne : K.Nonempty) {x : ℝ} (hx_Icc : x ∈ Set.Icc (sInf K) (sSup K)) (hx_not : x ∉ K) :
    ∃ u v : ℝ, IsBoundedGap K u v ∧ x ∈ Set.Ioo u v := by
  have hclosed : IsClosed K := hcomp.isClosed
  let S_L : Set ℝ := K ∩ Set.Iic x
  let S_R : Set ℝ := K ∩ Set.Ici x
  have hSL_ne : S_L.Nonempty := ⟨sInf K, hcomp.sInf_mem hne, hx_Icc.1⟩
  have hSR_ne : S_R.Nonempty := ⟨sSup K, hcomp.sSup_mem hne, hx_Icc.2⟩
  have hSL_closed : IsClosed S_L := hclosed.inter isClosed_Iic
  have hSR_closed : IsClosed S_R := hclosed.inter isClosed_Ici
  have hSL_bdd : BddAbove S_L := ⟨x, fun _ hy ↦ hy.2⟩
  have hSR_bdd : BddBelow S_R := ⟨x, fun _ hy ↦ hy.2⟩
  let u := sSup S_L
  let v := sInf S_R
  have hu_mem : u ∈ S_L := hSL_closed.csSup_mem hSL_ne hSL_bdd
  have hv_mem : v ∈ S_R := hSR_closed.csInf_mem hSR_ne hSR_bdd
  have hux : u < x := lt_of_le_of_ne hu_mem.2 fun h ↦ hx_not (h ▸ hu_mem.1)
  have hxv : x < v := lt_of_le_of_ne hv_mem.2 fun h ↦ hx_not (h.symm ▸ hv_mem.1)
  refine ⟨u, v, ⟨hux.trans hxv, hu_mem.1, hv_mem.1, ?_⟩, hux, hxv⟩
  rw [Set.disjoint_left]
  intro z hz_Ioo hz_K
  rcases le_or_gt z x with hzx | hxz
  · exact not_lt.mpr (le_csSup hSL_bdd ⟨hz_K, hzx⟩) hz_Ioo.1
  · exact not_lt.mpr (csInf_le hSR_bdd ⟨hz_K, hxz.le⟩) hz_Ioo.2

private lemma isBoundedGap_disjoint {K : Set ℝ} {u₁ v₁ u₂ v₂ : ℝ}
    (h1 : IsBoundedGap K u₁ v₁) (h2 : IsBoundedGap K u₂ v₂) (hne : (u₁, v₁) ≠ (u₂, v₂)) :
    Disjoint (Set.Ioo u₁ v₁) (Set.Ioo u₂ v₂) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have hu1 : u₁ ≤ u₂ := by
    by_contra hlt
    exact h2.2.2.2.notMem_of_mem_left ⟨not_le.mp hlt, hz1.1.trans hz2.2⟩ h1.2.1
  have hu2 : u₂ ≤ u₁ := by
    by_contra hlt
    exact h1.2.2.2.notMem_of_mem_left ⟨not_le.mp hlt, hz2.1.trans hz1.2⟩ h2.2.1
  have hv1 : v₁ ≤ v₂ := by
    by_contra hlt
    exact h1.2.2.2.notMem_of_mem_left ⟨hz1.1.trans hz2.2, not_le.mp hlt⟩ h2.2.2.1
  have hv2 : v₂ ≤ v₁ := by
    by_contra hlt
    exact h2.2.2.2.notMem_of_mem_left ⟨hz2.1.trans hz1.2, not_le.mp hlt⟩ h1.2.2.1
  exact hne (Prod.ext (le_antisymm hu1 hu2) (le_antisymm hv1 hv2))

private lemma finite_isBoundedGap_length_ge {K : Set ℝ} (hcomp : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) :
    {p : ℝ × ℝ | IsBoundedGap K p.1 p.2 ∧ δ ≤ p.2 - p.1}.Finite := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | IsBoundedGap K p.1 p.2 ∧ δ ≤ p.2 - p.1}
  let f : ℝ × ℝ → ℕ := fun p ↦ Nat.floor ((p.1 - sInf K) / δ)
  have hbddB : BddBelow K := hcomp.bddBelow
  have hbddA : BddAbove K := hcomp.bddAbove
  have hinj : Set.InjOn f S := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hnn1 : 0 ≤ (p₁.1 - sInf K) / δ :=
      div_nonneg (sub_nonneg.mpr (csInf_le hbddB hp₁.1.2.1)) hδ.le
    have hnn2 : 0 ≤ (p₂.1 - sInf K) / δ :=
      div_nonneg (sub_nonneg.mpr (csInf_le hbddB hp₂.1.2.1)) hδ.le
    have hl1 : (f p₁ : ℝ) ≤ (p₁.1 - sInf K) / δ := Nat.floor_le hnn1
    have hu1 : (p₁.1 - sInf K) / δ < (f p₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hl2 : (f p₂ : ℝ) ≤ (p₂.1 - sInf K) / δ := Nat.floor_le hnn2
    have hu2 : (p₂.1 - sInf K) / δ < (f p₂ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [heq] at hl1 hu1
    have h12 : p₁.1 - p₂.1 < δ := by
      have : (p₁.1 - sInf K) / δ - (p₂.1 - sInf K) / δ < 1 := by linarith
      rw [← sub_div, div_lt_one hδ] at this
      linarith
    have h21 : p₂.1 - p₁.1 < δ := by
      have : (p₂.1 - sInf K) / δ - (p₁.1 - sInf K) / δ < 1 := by linarith
      rw [← sub_div, div_lt_one hδ] at this
      linarith
    have hx_eq : p₁.1 = p₂.1 := by
      refine le_antisymm ?_ ?_
      · by_contra hgt
        have hlt : p₂.1 < p₁.1 := not_le.mp hgt
        exact hp₂.1.2.2.2.notMem_of_mem_left ⟨hlt, by linarith [hp₂.2]⟩ hp₁.1.2.1
      · by_contra hgt
        have hlt : p₁.1 < p₂.1 := not_le.mp hgt
        exact hp₁.1.2.2.2.notMem_of_mem_left ⟨hlt, by linarith [hp₁.2]⟩ hp₂.1.2.1
    have hy_eq : p₁.2 = p₂.2 := by
      refine le_antisymm ?_ ?_
      · by_contra hgt
        have hlt : p₂.2 < p₁.2 := not_le.mp hgt
        exact hp₁.1.2.2.2.notMem_of_mem_left ⟨hx_eq ▸ hp₂.1.1, hlt⟩ hp₂.1.2.2.1
      · by_contra hgt
        have hlt : p₁.2 < p₂.2 := not_le.mp hgt
        exact hp₂.1.2.2.2.notMem_of_mem_left ⟨hx_eq.symm ▸ hp₁.1.1, hlt⟩ hp₁.1.2.2.1
    exact Prod.ext hx_eq hy_eq
  let N : ℕ := Nat.ceil ((sSup K - sInf K) / δ) + 1
  have himg : f '' S ⊆ (Finset.range N : Set ℕ) := by
    rintro n ⟨p, hp, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range]
    have hle : (p.1 - sInf K) / δ ≤ (sSup K - sInf K) / δ :=
      div_le_div_of_nonneg_right (sub_le_sub_right (le_csSup hbddA hp.1.2.1) _) hδ.le
    have hceil : (sSup K - sInf K) / δ ≤ Nat.ceil ((sSup K - sInf K) / δ) := Nat.le_ceil _
    have hfloor : (f p : ℝ) ≤ (p.1 - sInf K) / δ :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr (csInf_le hbddB hp.1.2.1)) hδ.le)
    have hlt_N : (f p : ℝ) < N := by push_cast [N]; linarith
    exact_mod_cast hlt_N
  exact ((Finset.finite_toSet (Finset.range N)).subset himg).of_finite_image hinj

private noncomputable def gapCutoff (K : Set ℝ) (δ : ℝ) : Set ℝ :=
  Set.Icc (sInf K) (sSup K) \
    ⋃ p ∈ {p : ℝ × ℝ | IsBoundedGap K p.1 p.2 ∧ δ ≤ p.2 - p.1}, Set.Ioo p.1 p.2

private lemma gapCutoff_isClosed (K : Set ℝ) (δ : ℝ) : IsClosed (gapCutoff K δ) :=
  isClosed_Icc.sdiff (isOpen_biUnion fun _ _ ↦ isOpen_Ioo)

private lemma gapCutoff_isCompact (K : Set ℝ) (δ : ℝ) : IsCompact (gapCutoff K δ) :=
  isCompact_Icc.of_isClosed_subset (gapCutoff_isClosed K δ) Set.sdiff_subset

private lemma gapCutoff_antitone (K : Set ℝ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    gapCutoff K δ₁ ⊆ gapCutoff K δ₂ := by
  intro x ⟨hx_Icc, hx_not⟩
  refine ⟨hx_Icc, fun hx_in ↦ hx_not ?_⟩
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx_in
  exact mem_iUnion₂.mpr ⟨p, ⟨hp.1, hδ.trans hp.2⟩, hxp⟩

private lemma iInter_gapCutoff_eq {K : Set ℝ} (hcomp : IsCompact K) (hne : K.Nonempty)
    {c : ℝ} (hc : 0 < c) :
    (⋂ n : ℕ, gapCutoff K (c / ((n : ℝ) + 1))) = K := by
  ext x
  simp only [mem_iInter, gapCutoff, Set.mem_sdiff, mem_iUnion, exists_prop, not_exists, not_and]
  constructor
  · intro hx
    have hx_Icc : x ∈ Set.Icc (sInf K) (sSup K) := (hx 0).1
    by_contra hx_not
    obtain ⟨u, v, huv, hxu, hxv⟩ := exists_isBoundedGap_of_notMem hcomp hne hx_Icc hx_not
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr huv.1) hc)
    have hle : c / ((n : ℝ) + 1) ≤ v - u := by
      rw [div_le_iff₀ (by positivity)]
      have hn' := (lt_div_iff₀ hc).mp hn
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)] at hn'
      linarith
    exact (hx n).2 (u, v) ⟨huv, hle⟩ ⟨hxu, hxv⟩
  · intro hx n
    refine ⟨⟨csInf_le hcomp.bddBelow hx, le_csSup hcomp.bddAbove hx⟩, ?_⟩
    rintro p ⟨hp_gap, _⟩ hx_Ioo
    exact hp_gap.2.2.2.notMem_of_mem_left hx_Ioo hx

private noncomputable def gapScale {k : ℕ} (τ : Fin k → ℝ) (g : Fin k × (ℝ × ℝ)) : ℝ :=
  (1 + τ g.1) * (g.2.2 - g.2.1)

private def GapInvariant {k : ℕ} (F : Fin k → Set ℝ)
    (R : List (Fin k × (ℝ × ℝ))) (A : Fin k → Finset (ℝ × ℝ)) : Prop :=
  (∀ j, ∀ ab ∈ A j, ab.1 ≤ ab.2 ∧ ab.1 ∈ F j ∧ ab.2 ∈ F j) ∧
  (∀ j, ∀ ab₁ ∈ A j, ∀ ab₂ ∈ A j, ab₁ ≠ ab₂ → ab₁.2 < ab₂.1 ∨ ab₂.2 < ab₁.1) ∧
  (∀ j, ∀ ab ∈ A j,
    (ab.1 = sInf (F j) ∨ ∃ l, IsBoundedGap (F j) l ab.1 ∧ (j, (l, ab.1)) ∈ R) ∧
    (ab.2 = sSup (F j) ∨ ∃ r, IsBoundedGap (F j) ab.2 r ∧ (j, (ab.2, r)) ∈ R)) ∧
  (∀ j, (⋃ ab ∈ A j, Set.Icc ab.1 ab.2) =
    Set.Icc (sInf (F j)) (sSup (F j)) \
      ⋃ g ∈ R, ⋃ (_ : g.1 = j), Set.Ioo g.2.1 g.2.2) ∧
  (Set.Icc (∑ j, sInf (F j)) (∑ j, sSup (F j)) ⊆
    {z : ℝ | ∃ x : Fin k → ℝ, (∀ j, x j ∈ ⋃ ab ∈ A j, Set.Icc ab.1 ab.2) ∧ ∑ j, x j = z})

private lemma gapInvariant_init {k : ℕ} (F : Fin k → Set ℝ)
    (hcomp : ∀ j, IsCompact (F j)) (hne : ∀ j, (F j).Nonempty) :
    GapInvariant F [] (fun j ↦ {(sInf (F j), sSup (F j))}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j ab hab
    rw [Finset.mem_singleton] at hab
    subst hab
    exact ⟨csInf_le_csSup (hne j) (hcomp j).bddBelow (hcomp j).bddAbove,
      (hcomp j).sInf_mem (hne j), (hcomp j).sSup_mem (hne j)⟩
  · intro j ab₁ hab₁ ab₂ hab₂ hne_ab
    rw [Finset.mem_singleton] at hab₁ hab₂
    exact False.elim (hne_ab (hab₁.trans hab₂.symm))
  · intro j ab hab
    rw [Finset.mem_singleton] at hab
    subst hab
    exact ⟨Or.inl rfl, Or.inl rfl⟩
  · intro j
    simp
  · intro z hz
    obtain ⟨x, hx, hsum⟩ := finset_sum_mem_Icc Finset.univ
      (fun j _ ↦ csInf_le_csSup (hne j) (hcomp j).bddBelow (hcomp j).bddAbove) hz
    refine ⟨x, fun j ↦ ?_, hsum⟩
    simpa using hx j (Finset.mem_univ j)

private lemma gapInvariant_step {k : ℕ} (F : Fin k → Set ℝ) (τ : Fin k → ℝ)
    (hcomp : ∀ j, IsCompact (F j)) (hτ : ∀ j, 0 < τ j) (hT : ∀ j, HasThickness (F j) (τ j))
    (hgap_cov : ∀ (j₀ : Fin k) (u v : ℝ), IsBoundedGap (F j₀) u v →
      v - u ≤ ∑ j ∈ Finset.univ.erase j₀,
        min (sSup (F j) - sInf (F j)) ((τ j / (1 + τ j)) * ((1 + τ j₀) * (v - u))))
    {R : List (Fin k × (ℝ × ℝ))} {A : Fin k → Finset (ℝ × ℝ)}
    (hInv : GapInvariant F R A)
    {g : Fin k × (ℝ × ℝ)} (hg_gap : IsBoundedGap (F g.1) g.2.1 g.2.2)
    (hg_notR : g ∉ R)
    (hR_gaps : ∀ g' ∈ R, IsBoundedGap (F g'.1) g'.2.1 g'.2.2)
    (hR_scale : ∀ g' ∈ R, gapScale τ g ≤ gapScale τ g') :
    ∃ A' : Fin k → Finset (ℝ × ℝ), GapInvariant F (g :: R) A' := by
  classical
  let j₀ := g.1
  let u := g.2.1
  let v := g.2.2
  have huv_eq : g = (j₀, (u, v)) := rfl
  have hu_mem_set : u ∈ ⋃ ab ∈ A j₀, Set.Icc ab.1 ab.2 := by
    rw [hInv.2.2.2.1 j₀]
    refine ⟨⟨csInf_le (hcomp j₀).bddBelow hg_gap.2.1,
      le_csSup (hcomp j₀).bddAbove hg_gap.2.1⟩, ?_⟩
    intro h_in
    simp only [mem_iUnion, exists_prop] at h_in
    obtain ⟨g', hg'R, hj', hu_Ioo⟩ := h_in
    have hgap' : IsBoundedGap (F j₀) g'.2.1 g'.2.2 := hj' ▸ hR_gaps g' hg'R
    exact hgap'.2.2.2.notMem_of_mem_left hu_Ioo hg_gap.2.1
  obtain ⟨pq, hpq_mem, hu_pq⟩ := mem_iUnion₂.mp hu_mem_set
  have hpq_prop := hInv.1 j₀ pq hpq_mem
  have hv_le_q : v ≤ pq.2 := by
    by_contra hlt
    have hq_lt_v : pq.2 < v := not_le.mp hlt
    rcases eq_or_lt_of_le hu_pq.2 with huq | hu_lt_q
    · rcases (hInv.2.2.1 j₀ pq hpq_mem).2 with hq_sup | ⟨r, hr_gap, hrR⟩
      · have := le_csSup (hcomp j₀).bddAbove hg_gap.2.2.1
        linarith
      · have hr_eq_v : r = v := by
          refine le_antisymm ?_ ?_
          · by_contra hgt
            exact hr_gap.2.2.2.notMem_of_mem_left
              ⟨lt_of_eq_of_lt huq.symm hg_gap.1, not_le.mp hgt⟩ hg_gap.2.2.1
          · by_contra hlt'
            exact hg_gap.2.2.2.notMem_of_mem_left
              ⟨lt_of_eq_of_lt huq hr_gap.1, not_le.mp hlt'⟩ hr_gap.2.2.1
        apply hg_notR
        rw [show g = (j₀, (pq.2, r)) by rw [huv_eq, huq, hr_eq_v]]
        exact hrR
    · exact hg_gap.2.2.2.notMem_of_mem_left ⟨hu_lt_q, hq_lt_v⟩ hpq_prop.2.2
  let A_j0' := insert (v, pq.2) (insert (pq.1, u) ((A j₀).erase pq))
  let A' : Fin k → Finset (ℝ × ℝ) := fun j ↦ if j = j₀ then A_j0' else A j
  have hA_j0'_union : (⋃ ab ∈ A_j0', Set.Icc ab.1 ab.2) =
      (⋃ ab ∈ A j₀, Set.Icc ab.1 ab.2) \ Set.Ioo u v := by
    ext y
    simp only [A_j0', Finset.mem_insert, Finset.mem_erase, mem_iUnion, exists_prop,
      Set.mem_sdiff, mem_Icc, mem_Ioo]
    constructor
    · rintro ⟨ab, rfl | rfl | ⟨hab_ne, hab_mem⟩, hy1, hy2⟩
      · exact ⟨⟨pq, hpq_mem, hu_pq.1.trans (hg_gap.1.le.trans hy1), hy2⟩,
          fun ⟨hyu, _⟩ ↦ by linarith⟩
      · exact ⟨⟨pq, hpq_mem, hy1, hy2.trans (hg_gap.1.le.trans hv_le_q)⟩,
          fun ⟨_, hyv⟩ ↦ by linarith⟩
      · refine ⟨⟨ab, hab_mem, hy1, hy2⟩, fun ⟨hyu, hyv⟩ ↦ ?_⟩
        rcases hInv.2.1 j₀ ab hab_mem pq hpq_mem hab_ne with hL | hR <;> linarith [hu_pq.1]
    · rintro ⟨⟨ab, hab_mem, hy1, hy2⟩, hy_not⟩
      by_cases hab_pq : ab = pq
      · rw [hab_pq] at hy1 hy2
        rcases le_or_gt y u with hyu | huy
        · exact ⟨(pq.1, u), Or.inr (Or.inl rfl), hy1, hyu⟩
        · have hvy : v ≤ y := by_contra fun hlt ↦ hy_not ⟨huy, not_le.mp hlt⟩
          exact ⟨(v, pq.2), Or.inl rfl, hvy, hy2⟩
      · exact ⟨ab, Or.inr (Or.inr ⟨hab_pq, hab_mem⟩), hy1, hy2⟩
  refine ⟨A', ?_, ?_, ?_, ?_, ?_⟩
  · intro j ab hab
    by_cases hj : j = j₀
    · subst hj
      simp only [A', ↓reduceIte, A_j0', Finset.mem_insert, Finset.mem_erase] at hab
      rcases hab with rfl | rfl | ⟨_, hab_mem⟩
      · exact ⟨hv_le_q, hg_gap.2.2.1, hpq_prop.2.2⟩
      · exact ⟨hu_pq.1, hpq_prop.2.1, hg_gap.2.1⟩
      · exact hInv.1 j₀ ab hab_mem
    · simp only [A', hj, ↓reduceIte] at hab
      exact hInv.1 j ab hab
  · intro j ab₁ hab₁ ab₂ hab₂ hne_ab
    by_cases hj : j = j₀
    · subst hj
      simp only [A', ↓reduceIte, A_j0', Finset.mem_insert, Finset.mem_erase] at hab₁ hab₂
      rcases hab₁ with rfl | rfl | ⟨h1_ne, h1_mem⟩ <;>
        rcases hab₂ with rfl | rfl | ⟨h2_ne, h2_mem⟩
      · exact False.elim (hne_ab rfl)
      · exact Or.inr hg_gap.1
      · rcases hInv.2.1 j₀ pq hpq_mem ab₂ h2_mem h2_ne.symm with hL | hR
        · exact Or.inl hL
        · exact Or.inr (lt_of_lt_of_le hR (hu_pq.1.trans hg_gap.1.le))
      · exact Or.inl hg_gap.1
      · exact False.elim (hne_ab rfl)
      · rcases hInv.2.1 j₀ pq hpq_mem ab₂ h2_mem h2_ne.symm with hL | hR
        · exact Or.inl (hu_pq.2.trans_lt hL)
        · exact Or.inr hR
      · rcases hInv.2.1 j₀ ab₁ h1_mem pq hpq_mem h1_ne with hL | hR
        · exact Or.inl (lt_of_lt_of_le hL (hu_pq.1.trans hg_gap.1.le))
        · exact Or.inr hR
      · rcases hInv.2.1 j₀ ab₁ h1_mem pq hpq_mem h1_ne with hL | hR
        · exact Or.inl hL
        · exact Or.inr (hu_pq.2.trans_lt hR)
      · exact hInv.2.1 j₀ ab₁ h1_mem ab₂ h2_mem hne_ab
    · simp only [A', hj, ↓reduceIte] at hab₁ hab₂
      exact hInv.2.1 j ab₁ hab₁ ab₂ hab₂ hne_ab
  · intro j ab hab
    by_cases hj : j = j₀
    · subst hj
      simp only [A', ↓reduceIte, A_j0', Finset.mem_insert, Finset.mem_erase] at hab
      rcases hab with rfl | rfl | ⟨_, hab_mem⟩
      · refine ⟨Or.inr ⟨u, hg_gap, List.mem_cons_self⟩, ?_⟩
        rcases (hInv.2.2.1 j₀ pq hpq_mem).2 with hsup | ⟨r, hr, hrR⟩
        · exact Or.inl hsup
        · exact Or.inr ⟨r, hr, List.mem_cons_of_mem _ hrR⟩
      · refine ⟨?_, Or.inr ⟨v, hg_gap, List.mem_cons_self⟩⟩
        rcases (hInv.2.2.1 j₀ pq hpq_mem).1 with hinf | ⟨l, hl, hlR⟩
        · exact Or.inl hinf
        · exact Or.inr ⟨l, hl, List.mem_cons_of_mem _ hlR⟩
      · obtain ⟨hL, hR⟩ := hInv.2.2.1 j₀ ab hab_mem
        exact ⟨hL.imp id fun ⟨l, hl, hmem⟩ ↦ ⟨l, hl, List.mem_cons_of_mem _ hmem⟩,
          hR.imp id fun ⟨r, hr, hmem⟩ ↦ ⟨r, hr, List.mem_cons_of_mem _ hmem⟩⟩
    · simp only [A', hj, ↓reduceIte] at hab
      obtain ⟨hL, hR⟩ := hInv.2.2.1 j ab hab
      exact ⟨hL.imp id fun ⟨l, hl, hmem⟩ ↦ ⟨l, hl, List.mem_cons_of_mem _ hmem⟩,
        hR.imp id fun ⟨r, hr, hmem⟩ ↦ ⟨r, hr, List.mem_cons_of_mem _ hmem⟩⟩
  · intro j
    by_cases hj : j = j₀
    · subst hj
      simp only [A', ↓reduceIte]
      rw [hA_j0'_union, hInv.2.2.2.1 j₀]
      ext y
      simp only [Set.mem_sdiff, mem_iUnion, exists_prop, List.mem_cons]
      constructor
      · rintro ⟨⟨hy_Icc, hy_notR⟩, hy_notuv⟩
        refine ⟨hy_Icc, ?_⟩
        rintro ⟨g', rfl | hg'R, hj', hy_g'⟩
        · exact hy_notuv hy_g'
        · exact hy_notR ⟨g', hg'R, hj', hy_g'⟩
      · rintro ⟨hy_Icc, hy_not⟩
        refine ⟨⟨hy_Icc, fun ⟨g', hg'R, hj', hy_g'⟩ ↦ hy_not ⟨g', Or.inr hg'R, hj', hy_g'⟩⟩,
          fun hy_uv ↦ hy_not ⟨g, Or.inl rfl, rfl, hy_uv⟩⟩
    · simp only [A', hj, ↓reduceIte]
      rw [hInv.2.2.2.1 j]
      congr 1
      ext y
      simp only [mem_iUnion, exists_prop, List.mem_cons]
      constructor
      · rintro ⟨g', hg'R, hj', hy_g'⟩
        exact ⟨g', Or.inr hg'R, hj', hy_g'⟩
      · rintro ⟨g', rfl | hg'R, hj', hy_g'⟩
        · exact False.elim (hj hj'.symm)
        · exact ⟨g', hg'R, hj', hy_g'⟩
  · intro z hz
    obtain ⟨x, hx, hsum⟩ := hInv.2.2.2.2 hz
    by_cases hx_in : x j₀ ∈ Set.Ioo u v
    · let S : Finset (Fin k) := Finset.univ.erase j₀
      have hex : ∀ j ∈ S, ∃ ab, ab ∈ A j ∧ x j ∈ Set.Icc ab.1 ab.2 := fun j _ ↦ by
        simpa only [mem_iUnion, exists_prop] using hx j
      choose ab hab_mem hx_ab using hex
      have hscale_gap : ∀ (j : Fin k) (p q : ℝ), (j, (p, q)) ∈ R →
          (τ j / (1 + τ j)) * ((1 + τ j₀) * (v - u)) ≤ τ j * (q - p) := by
        intro j p q hmem
        have hpos_den : 0 < 1 + τ j := by linarith [hτ j]
        have hle_sc := hR_scale (j, (p, q)) hmem
        dsimp only [gapScale] at hle_sc
        calc (τ j / (1 + τ j)) * ((1 + τ j₀) * (v - u))
            ≤ (τ j / (1 + τ j)) * ((1 + τ j) * (q - p)) :=
              mul_le_mul_of_nonneg_left hle_sc (div_nonneg (hτ j).le hpos_den.le)
          _ = τ j * (q - p) := by field_simp [hpos_den.ne']
      have hlen_ge : ∀ (j : Fin k) (hj : j ∈ S),
          min (sSup (F j) - sInf (F j)) ((τ j / (1 + τ j)) * ((1 + τ j₀) * (v - u))) ≤
            (ab j hj).2 - (ab j hj).1 := by
        intro j hj
        have hmem := hab_mem j hj
        obtain ⟨hL_ep, hR_ep⟩ := hInv.2.2.1 j (ab j hj) hmem
        rcases hL_ep with hinf | ⟨l, hl_gap, hlR⟩ <;>
          rcases hR_ep with hsup | ⟨r, hr_gap, hrR⟩
        · rw [hinf, hsup]
          exact min_le_left _ _
        · have hbd := ((hT j).2 (ab j hj).2 r hr_gap).1.1
          have hsc := hscale_gap j (ab j hj).2 r hrR
          exact (min_le_right _ _).trans (by linarith)
        · have hbd := ((hT j).2 l (ab j hj).1 hl_gap).2.1
          have hsc := hscale_gap j l (ab j hj).1 hlR
          exact (min_le_right _ _).trans (by linarith)
        · have hle_ab := (hInv.1 j (ab j hj) hmem).1
          rcases le_total (r - (ab j hj).2) ((ab j hj).1 - l) with hcmp | hcmp
          · have hbd := ((hT j).2 (ab j hj).2 r hr_gap).1.2 l (ab j hj).1 hl_gap hle_ab hcmp
            have hsc := hscale_gap j (ab j hj).2 r hrR
            exact (min_le_right _ _).trans (by linarith)
          · have hbd := ((hT j).2 l (ab j hj).1 hl_gap).2.2 (ab j hj).2 r hr_gap hle_ab hcmp
            have hsc := hscale_gap j l (ab j hj).1 hlR
            exact (min_le_right _ _).trans (by linarith)
      let a_fn : Fin k → ℝ := fun j ↦ if hj : j ∈ S then (ab j hj).1 else 0
      let b_fn : Fin k → ℝ := fun j ↦ if hj : j ∈ S then (ab j hj).2 else 0
      have hab_le : ∀ j ∈ S, a_fn j ≤ b_fn j := fun j hj ↦ by
        simp only [a_fn, b_fn, hj, ↓reduceDIte]
        exact (hInv.1 j (ab j hj) (hab_mem j hj)).1
      have hlen_sum : v - u ≤ (∑ j ∈ S, b_fn j) - (∑ j ∈ S, a_fn j) := by
        calc v - u
            ≤ ∑ j ∈ S, min (sSup (F j) - sInf (F j))
                ((τ j / (1 + τ j)) * ((1 + τ j₀) * (v - u))) := hgap_cov j₀ u v hg_gap
          _ ≤ ∑ j ∈ S, (b_fn j - a_fn j) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              simp only [a_fn, b_fn, hj, ↓reduceDIte]
              exact hlen_ge j hj
          _ = (∑ j ∈ S, b_fn j) - (∑ j ∈ S, a_fn j) := Finset.sum_sub_distrib _ _
      have hs_Icc : ∑ j ∈ S, x j ∈ Set.Icc (∑ j ∈ S, a_fn j) (∑ j ∈ S, b_fn j) := by
        constructor <;> refine Finset.sum_le_sum fun j hj ↦ ?_
        · simp only [a_fn, hj, ↓reduceDIte]; exact (hx_ab j hj).1
        · simp only [b_fn, hj, ↓reduceDIte]; exact (hx_ab j hj).2
      have hsum_split : x j₀ + ∑ j ∈ S, x j = z := by
        simpa [S, Finset.add_sum_erase Finset.univ x (Finset.mem_univ j₀)] using hsum
      rcases le_total (x j₀ - u) ((∑ j ∈ S, b_fn j) - ∑ j ∈ S, x j) with hup | hdn
      · have htgt : (∑ j ∈ S, x j) + (x j₀ - u) ∈
            Set.Icc (∑ j ∈ S, a_fn j) (∑ j ∈ S, b_fn j) :=
          ⟨hs_Icc.1.trans (by linarith [hx_in.1]), by linarith⟩
        obtain ⟨y, hy_Icc, hy_sum⟩ := finset_sum_mem_Icc S hab_le htgt
        refine ⟨fun j ↦ if j = j₀ then u else y j, fun j ↦ ?_, ?_⟩
        · by_cases hj : j = j₀
          · subst hj
            simp only [A', ↓reduceIte, A_j0', mem_iUnion, Finset.mem_insert, mem_Icc]
            exact ⟨(pq.1, u), Or.inr (Or.inl rfl), hu_pq.1, le_rfl⟩
          · have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
            simp only [A', hj, ↓reduceIte, mem_iUnion]
            refine ⟨ab j hjS, hab_mem j hjS, ?_⟩
            simpa [a_fn, b_fn, hjS] using hy_Icc j hjS
        · have hsplit' : (∑ j, if j = j₀ then u else y j) =
              u + ∑ j ∈ S, if j = j₀ then u else y j := by
            simp [S]
          have hS_eq : (∑ j ∈ S, if j = j₀ then u else y j) = ∑ j ∈ S, y j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [(Finset.mem_erase.mp hj).1]
          rw [hsplit', hS_eq, hy_sum]
          linarith [hsum_split]
      · have htgt : (∑ j ∈ S, x j) - (v - x j₀) ∈
            Set.Icc (∑ j ∈ S, a_fn j) (∑ j ∈ S, b_fn j) :=
          ⟨by linarith [hx_in.1, hx_in.2, hdn, hlen_sum],
            (sub_le_self _ (sub_nonneg.mpr hx_in.2.le)).trans hs_Icc.2⟩
        obtain ⟨y, hy_Icc, hy_sum⟩ := finset_sum_mem_Icc S hab_le htgt
        refine ⟨fun j ↦ if j = j₀ then v else y j, fun j ↦ ?_, ?_⟩
        · by_cases hj : j = j₀
          · subst hj
            simp only [A', ↓reduceIte, A_j0', mem_iUnion, Finset.mem_insert, mem_Icc]
            exact ⟨(v, pq.2), Or.inl rfl, le_rfl, hv_le_q⟩
          · have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
            simp only [A', hj, ↓reduceIte, mem_iUnion]
            refine ⟨ab j hjS, hab_mem j hjS, ?_⟩
            simpa [a_fn, b_fn, hjS] using hy_Icc j hjS
        · have hsplit' : (∑ j, if j = j₀ then v else y j) =
              v + ∑ j ∈ S, if j = j₀ then v else y j := by
            simp [S]
          have hS_eq : (∑ j ∈ S, if j = j₀ then v else y j) = ∑ j ∈ S, y j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [(Finset.mem_erase.mp hj).1]
          rw [hsplit', hS_eq, hy_sum]
          linarith [hsum_split]
    · refine ⟨x, fun j ↦ ?_, hsum⟩
      by_cases hj : j = j₀
      · subst hj
        simp only [A', ↓reduceIte]
        rw [hA_j0'_union]
        exact ⟨hx j₀, hx_in⟩
      · simp only [A', hj, ↓reduceIte]
        exact hx j

private lemma cutoff_sumset_cover {k : ℕ} (F : Fin k → Set ℝ) (τ : Fin k → ℝ)
    (hcomp : ∀ j, IsCompact (F j)) (hne : ∀ j, (F j).Nonempty)
    (hτ : ∀ j, 0 < τ j) (hT : ∀ j, HasThickness (F j) (τ j))
    (hgap_cov : ∀ (j₀ : Fin k) (u v : ℝ), IsBoundedGap (F j₀) u v →
      v - u ≤ ∑ j ∈ Finset.univ.erase j₀,
        min (sSup (F j) - sInf (F j)) ((τ j / (1 + τ j)) * ((1 + τ j₀) * (v - u))))
    {Λ : ℝ} (hΛ : 0 < Λ) :
    Set.Icc (∑ j, sInf (F j)) (∑ j, sSup (F j)) ⊆
      (fun x : Fin k → ℝ ↦ ∑ j, x j) ''
        Set.univ.pi (fun j ↦ gapCutoff (F j) (Λ / (1 + τ j))) := by
  classical
  let G_j : ∀ j : Fin k, Set (ℝ × ℝ) := fun j ↦
    {p : ℝ × ℝ | IsBoundedGap (F j) p.1 p.2 ∧ Λ / (1 + τ j) ≤ p.2 - p.1}
  have hG_fin : ∀ j : Fin k, (G_j j).Finite := fun j ↦
    finite_isBoundedGap_length_ge (hcomp j) (div_pos hΛ (by linarith [hτ j]))
  let S_all : Finset (Fin k × (ℝ × ℝ)) :=
    Finset.univ.biUnion fun j ↦ ((hG_fin j).toFinset).image fun p ↦ (j, p)
  have hS_mem : ∀ g : Fin k × (ℝ × ℝ), g ∈ S_all ↔
      IsBoundedGap (F g.1) g.2.1 g.2.2 ∧ Λ ≤ gapScale τ g := fun g ↦ by
    simp only [S_all, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq, G_j, true_and, gapScale]
    constructor
    · rintro ⟨j, p, ⟨hp, hlen⟩, rfl⟩
      exact ⟨hp, (div_le_iff₀' (by linarith [hτ j])).mp hlen⟩
    · rintro ⟨hg, hlen⟩
      exact ⟨g.1, g.2, ⟨hg, (div_le_iff₀' (by linarith [hτ g.1])).mpr hlen⟩, Prod.ext rfl rfl⟩
  have hbuild : ∀ (n : ℕ) (R_set : Finset (Fin k × (ℝ × ℝ))),
      R_set.card = n → R_set ⊆ S_all →
      (∀ g ∈ R_set, ∀ g' ∈ S_all, gapScale τ g < gapScale τ g' → g' ∈ R_set) →
      ∃ (R : List (Fin k × (ℝ × ℝ))) (A : Fin k → Finset (ℝ × ℝ)),
        (∀ g, g ∈ R ↔ g ∈ R_set) ∧ GapInvariant F R A := by
    intro n
    induction n with
    | zero =>
      intro R_set hcard _ _
      rw [Finset.card_eq_zero] at hcard
      subst hcard
      exact ⟨[], fun j ↦ {(sInf (F j), sSup (F j))}, fun g ↦ by simp,
        gapInvariant_init F hcomp hne⟩
    | succ n ih =>
      intro R_set hcard hsub hup
      have hne_R : R_set.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos n)
      obtain ⟨g, hg_mem, hg_min⟩ := R_set.exists_min_image (gapScale τ) hne_R
      let R_set' := R_set.erase g
      have hcard' : R_set'.card = n := by
        rw [Finset.card_erase_of_mem hg_mem, hcard, Nat.succ_sub_one]
      have hsub' : R_set' ⊆ S_all := (Finset.erase_subset g R_set).trans hsub
      have hup' : ∀ g₁ ∈ R_set', ∀ g₂ ∈ S_all, gapScale τ g₁ < gapScale τ g₂ → g₂ ∈ R_set' := by
        intro g₁ hg₁ g₂ hg₂ hlt
        have hg₁R := Finset.mem_of_mem_erase hg₁
        have hg₂R := hup g₁ hg₁R g₂ hg₂ hlt
        refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, hg₂R⟩
        subst heq
        exact (hg_min g₁ hg₁R).not_gt hlt
      obtain ⟨R', A', hR'_iff, hInv'⟩ := ih R_set' hcard' hsub' hup'
      have hg_gap : IsBoundedGap (F g.1) g.2.1 g.2.2 := ((hS_mem g).mp (hsub hg_mem)).1
      have hg_notR : g ∉ R' := fun hc ↦ Finset.notMem_erase g R_set ((hR'_iff g).mp hc)
      have hR_gaps : ∀ g' ∈ R', IsBoundedGap (F g'.1) g'.2.1 g'.2.2 := fun g' hg' ↦
        ((hS_mem g').mp (hsub' ((hR'_iff g').mp hg'))).1
      have hR_scale : ∀ g' ∈ R', gapScale τ g ≤ gapScale τ g' := fun g' hg' ↦
        hg_min g' (Finset.mem_of_mem_erase ((hR'_iff g').mp hg'))
      obtain ⟨A'', hInv''⟩ := gapInvariant_step F τ hcomp hτ hT hgap_cov hInv'
        hg_gap hg_notR hR_gaps hR_scale
      refine ⟨g :: R', A'', fun g' ↦ ?_, hInv''⟩
      rw [List.mem_cons, hR'_iff g', Finset.mem_erase]
      exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ hg_mem) And.right,
        fun h ↦ if heq : g' = g then Or.inl heq else Or.inr ⟨heq, h⟩⟩
  obtain ⟨R, A, hR_iff, hInv⟩ := hbuild S_all.card S_all rfl Subset.rfl fun _ _ _ hg' _ ↦ hg'
  intro z hz
  obtain ⟨x, hx, hsum⟩ := hInv.2.2.2.2 hz
  refine ⟨x, fun j _ ↦ ?_, hsum⟩
  have hx_mem := hx j
  rw [hInv.2.2.2.1 j] at hx_mem
  refine ⟨hx_mem.1, fun hx_in ↦ hx_mem.2 ?_⟩
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx_in
  have hj_gap : (j, p) ∈ S_all := (hS_mem (j, p)).mpr
    ⟨hp.1, (div_le_iff₀' (by linarith [hτ j])).mp hp.2⟩
  exact mem_iUnion₂.mpr ⟨(j, p), (hR_iff (j, p)).mpr hj_gap,
    mem_iUnion.mpr ⟨rfl, hxp⟩⟩

/-- **$\Lambda$-scale Newhouse thickness sumset theorem**: if nonempty compact sets
$F_0, \dots, F_{k-1} \subseteq \mathbb{R}$ have thicknesses $\tau_j > 0$ such that every
bounded gap $(u, v)$ of any $F_{j_0}$ satisfies
$v - u \le \sum_{j \ne j_0} \min(\sup F_j - \inf F_j,
  \frac{\tau_j}{1 + \tau_j}(1 + \tau_{j_0})(v - u))$,
then their Minkowski sumset equals $\bigl[\sum_j \inf F_j, \sum_j \sup F_j\bigr]$. -/
theorem sumset_eq_Icc_of_hasThickness {k : ℕ} (F : Fin k → Set ℝ) (τ : Fin k → ℝ)
    (hcomp : ∀ j, IsCompact (F j)) (hne : ∀ j, (F j).Nonempty)
    (hτ : ∀ j, 0 < τ j) (hT : ∀ j, HasThickness (F j) (τ j))
    (hgap_cov : ∀ (j₀ : Fin k) (u v : ℝ), IsBoundedGap (F j₀) u v →
      v - u ≤ ∑ j ∈ Finset.univ.erase j₀,
        min (sSup (F j) - sInf (F j)) ((τ j / (1 + τ j)) * ((1 + τ j₀) * (v - u)))) :
    (fun x : Fin k → ℝ ↦ ∑ j, x j) '' (Set.univ.pi F) =
      Set.Icc (∑ j, sInf (F j)) (∑ j, sSup (F j)) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨Finset.sum_le_sum fun j _ ↦ csInf_le (hcomp j).bddBelow (hx j (mem_univ j)),
      Finset.sum_le_sum fun j _ ↦ le_csSup (hcomp j).bddAbove (hx j (mem_univ j))⟩
  · let K : Fin k → ℕ → Set ℝ := fun j n ↦
      gapCutoff (F j) ((1 / (1 + τ j)) / ((n : ℝ) + 1))
    have hK_anti : ∀ j, Antitone (K j) := fun j m n hmn ↦ by
      refine gapCutoff_antitone (F j) ?_
      exact div_le_div_of_nonneg_left (one_div_nonneg.mpr (by linarith [hτ j]))
        (by positivity) (by gcongr)
    have hK_comp : ∀ j n, IsCompact (K j n) := fun j n ↦ gapCutoff_isCompact _ _
    have hK_eq : ∀ j, (⋂ n : ℕ, K j n) = F j := fun j ↦
      iInter_gapCutoff_eq (hcomp j) (hne j) (one_div_pos.mpr (by linarith [hτ j]))
    have hcont : Continuous (fun x : Fin k → ℝ ↦ ∑ j, x j) := by
      clear * -
      have hsub : ∀ s : Finset (Fin k), Continuous (fun x : Fin k → ℝ ↦ ∑ j ∈ s, x j) := by
        intro s
        induction s using Finset.induction with
        | empty => simpa using continuous_const
        | @insert j s hj ih =>
          have hstep : Continuous (fun x : Fin k → ℝ ↦ x j + ∑ i ∈ s, x i) :=
            continuous_add.comp ((continuous_apply j).prodMk ih)
          simpa only [Finset.sum_insert hj] using hstep
      exact hsub Finset.univ
    have himg := iInter_continuous_image_pi hK_anti hK_comp hcont
    simp_rw [hK_eq] at himg
    rw [himg]
    refine subset_iInter fun n ↦ ?_
    have hdiv : ∀ j : Fin k, (1 / (1 + τ j)) / ((n : ℝ) + 1) =
        (1 / ((n : ℝ) + 1)) / (1 + τ j) := fun j ↦ by ring
    simp_rw [K, hdiv]
    exact cutoff_sumset_cover F τ hcomp hne hτ hT hgap_cov (one_div_pos.mpr (by positivity))

private def NewhouseState (A B : Set ℝ) (δ : ℝ) (a₁ a₂ b₁ b₂ : ℝ) : Prop :=
  a₁ ≤ a₂ ∧ a₁ ∈ A ∧ a₂ ∈ A ∧
  b₁ ≤ b₂ ∧ b₁ ∈ B ∧ b₂ ∈ B ∧
  a₁ ≤ b₂ ∧ b₁ ≤ a₂ ∧
  (¬ ∃ u v : ℝ, IsBoundedGap B u v ∧ u < a₁ ∧ a₂ < v) ∧
  (¬ ∃ u v : ℝ, IsBoundedGap A u v ∧ u < b₁ ∧ b₂ < v) ∧
  (a₁ = sInf A ∨ ∃ l, IsBoundedGap A l a₁ ∧ δ ≤ a₁ - l) ∧
  (a₂ = sSup A ∨ ∃ r, IsBoundedGap A a₂ r ∧ δ ≤ r - a₂) ∧
  (b₁ = sInf B ∨ ∃ l, IsBoundedGap B l b₁ ∧ δ ≤ b₁ - l) ∧
  (b₂ = sSup B ∨ ∃ r, IsBoundedGap B b₂ r ∧ δ ≤ r - b₂)

private lemma newhouseState_symm {A B : Set ℝ} {δ a₁ a₂ b₁ b₂ : ℝ}
    (h : NewhouseState A B δ a₁ a₂ b₁ b₂) :
    NewhouseState B A δ b₁ b₂ a₁ a₂ :=
  ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.1, h.2.1, h.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩

private lemma newhouseState_anti {A B : Set ℝ} {δ₁ δ₂ a₁ a₂ b₁ b₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (h : NewhouseState A B δ₂ a₁ a₂ b₁ b₂) :
    NewhouseState A B δ₁ a₁ a₂ b₁ b₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1.imp id fun ⟨l, hl, hle⟩ ↦ ⟨l, hl, hδ.trans hle⟩,
    h.2.2.2.2.2.2.2.2.2.2.2.1.imp id fun ⟨r, hr, hle⟩ ↦ ⟨r, hr, hδ.trans hle⟩,
    h.2.2.2.2.2.2.2.2.2.2.2.2.1.imp id fun ⟨l, hl, hle⟩ ↦ ⟨l, hl, hδ.trans hle⟩,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.imp id fun ⟨r, hr, hle⟩ ↦ ⟨r, hr, hδ.trans hle⟩⟩

private lemma newhouse_step_left {A B : Set ℝ} {τA τB : ℝ} (hτB : 0 < τB)
    (hprod : 1 ≤ τA * τB) (hTA : HasThickness A τA) (hTB : HasThickness B τB)
    {δ₀ : ℝ} {a₁ a₂ b₁ b₂ u v : ℝ} (huv : IsBoundedGap A u v)
    (huv_in : a₁ ≤ u ∧ v ≤ a₂) (huv_ge : δ₀ ≤ v - u)
    (hmaxB : ∀ u' v' : ℝ, IsBoundedGap B u' v' → b₁ ≤ u' → v' ≤ b₂ → δ₀ ≤ v' - u' →
      v' - u' ≤ v - u)
    (hSt : NewhouseState A B (v - u) a₁ a₂ b₁ b₂) :
    (NewhouseState A B (v - u) a₁ u b₁ b₂) ∨ (NewhouseState A B (v - u) v a₂ b₁ b₂) := by
  obtain ⟨_, ha₁A, ha₂A, hb₁₂, hb₁B, hb₂B, ha₁b₂, hb₁a₂,
    hnotB, hnotA, ha₁_gap, ha₂_gap, hb₁_gap, hb₂_gap⟩ := hSt
  have huv_pos : 0 < v - u := sub_pos.mpr huv.1
  have hu_ge : a₁ + τA * (v - u) ≤ u := by
    rcases ha₁_gap with hinf | ⟨l, hl_gap, hlen⟩
    · exact hinf ▸ (hTA.2 u v huv).1.1
    · exact (hTA.2 u v huv).1.2 l a₁ hl_gap huv_in.1 hlen
  have hv_le : v + τA * (v - u) ≤ a₂ := by
    rcases ha₂_gap with hsup | ⟨r, hr_gap, hlen⟩
    · exact hsup ▸ (hTA.2 u v huv).2.1
    · exact (hTA.2 u v huv).2.2 a₂ r hr_gap huv_in.2 hlen
  have hB_gap_bounds : ∀ {lB rB x : ℝ}, IsBoundedGap B lB rB →
      lB < x → x < rB → b₁ ≤ x → x ≤ b₂ → b₁ ≤ lB ∧ rB ≤ b₂ := by
    intro lB rB x hgap_B hlx hxr hb₁x hxb₂
    refine ⟨?_, ?_⟩
    · by_contra hlt
      exact hgap_B.2.2.2.notMem_of_mem_left ⟨not_le.mp hlt, hb₁x.trans_lt hxr⟩ hb₁B
    · by_contra hlt
      exact hgap_B.2.2.2.notMem_of_mem_left ⟨hlx.trans_le hxb₂, not_le.mp hlt⟩ hb₂B
  have hB_bridge : ∀ {lB rB c₁ c₂ : ℝ}, IsBoundedGap B lB rB →
      b₁ ≤ lB → rB ≤ b₂ → lB < c₁ → c₂ < rB → τA * (v - u) ≤ c₂ - c₁ →
      v - u < lB - b₁ ∧ v - u < b₂ - rB ∧ v - u < τB * (rB - lB) := by
    intro lB rB c₁ c₂ hgap_B hb₁l hrb₂ hlB hrB hlen_c
    have hgap_len : rB - lB ≤ v - u := by
      by_contra hlt
      have hgt : v - u < rB - lB := not_le.mp hlt
      exact hgt.not_ge (hmaxB lB rB hgap_B hb₁l hrb₂ (huv_ge.trans hgt.le))
    have hlB_br : b₁ + τB * (rB - lB) ≤ lB := by
      rcases hb₁_gap with hinf | ⟨l', hl'_gap, hl'_len⟩
      · exact hinf ▸ (hTB.2 lB rB hgap_B).1.1
      · exact (hTB.2 lB rB hgap_B).1.2 l' b₁ hl'_gap hb₁l (hgap_len.trans hl'_len)
    have hrB_br : rB + τB * (rB - lB) ≤ b₂ := by
      rcases hb₂_gap with hsup | ⟨r', hr'_gap, hr'_len⟩
      · exact hsup ▸ (hTB.2 lB rB hgap_B).2.1
      · exact (hTB.2 lB rB hgap_B).2.2 b₂ r' hr'_gap hrb₂ (hgap_len.trans hr'_len)
    have h_strict : v - u < τB * (rB - lB) := by
      have h1 : τA * (v - u) < rB - lB := by linarith
      have h2 : τB * (τA * (v - u)) < τB * (rB - lB) := mul_lt_mul_of_pos_left h1 hτB
      have h3 : 1 * (v - u) ≤ (τA * τB) * (v - u) :=
        mul_le_mul_of_nonneg_right hprod huv_pos.le
      linarith
    exact ⟨by linarith, by linarith, h_strict⟩
  have hmeet_any : b₁ ≤ u ∨ v ≤ b₂ := by
    by_contra hnone
    push Not at hnone
    exact hnotA ⟨u, v, huv, hnone.1, hnone.2⟩
  by_cases hI1 : b₁ ≤ u ∧ ¬ ∃ lB rB : ℝ, IsBoundedGap B lB rB ∧ lB < a₁ ∧ u < rB
  · refine Or.inl ⟨by linarith, ha₁A, huv.2.1, hb₁₂, hb₁B, hb₂B, ha₁b₂, hI1.1,
      hI1.2, hnotA, ha₁_gap, Or.inr ⟨v, huv, le_rfl⟩, hb₁_gap, hb₂_gap⟩
  · refine Or.inr ⟨by linarith, huv.2.2.1, ha₂A, hb₁₂, hb₁B, hb₂B, ?_, hb₁a₂,
      ?_, hnotA, Or.inr ⟨u, huv, le_rfl⟩, ha₂_gap, hb₁_gap, hb₂_gap⟩
    · by_cases hbu : b₁ ≤ u
      · have hex : ∃ lB rB : ℝ, IsBoundedGap B lB rB ∧ lB < a₁ ∧ u < rB :=
          by_contra fun hnot ↦ hI1 ⟨hbu, hnot⟩
        obtain ⟨lB, rB, hgap_B, hlBa, hurB⟩ := hex
        let x := max a₁ b₁
        have hx_lB : lB < x := hlBa.trans_le (le_max_left _ _)
        have hx_rB : x < rB := (max_le huv_in.1 hbu).trans_lt hurB
        obtain ⟨hb₁l, hrb₂⟩ := hB_gap_bounds hgap_B hx_lB hx_rB (le_max_right _ _)
          (max_le ha₁b₂ hb₁₂)
        have ⟨_, hbr_R, _⟩ := hB_bridge hgap_B hb₁l hrb₂ hlBa hurB (by linarith)
        linarith [hurB]
      · exact hmeet_any.resolve_left hbu
    · rintro ⟨lB', rB', hgap_B', hlB'v, ha₂rB'⟩
      have hv_le_b₂ : v ≤ b₂ := by
        by_cases hbu : b₁ ≤ u
        · obtain ⟨lB, rB, hgap_B, hlBa, hurB⟩ := by_contra fun hnot ↦ hI1 ⟨hbu, hnot⟩
          let x := max a₁ b₁
          obtain ⟨hb₁l, hrb₂⟩ := hB_gap_bounds hgap_B (hlBa.trans_le (le_max_left _ _))
            ((max_le huv_in.1 hbu).trans_lt hurB) (le_max_right _ _) (max_le ha₁b₂ hb₁₂)
          have ⟨_, hbr_R, _⟩ := hB_bridge hgap_B hb₁l hrb₂ hlBa hurB (by linarith)
          linarith [hurB]
        · exact hmeet_any.resolve_left hbu
      let x' := max v b₁
      have hx'_lB' : lB' < x' := hlB'v.trans_le (le_max_left _ _)
      have hx'_rB' : x' < rB' := (max_le (by linarith) hb₁a₂).trans_lt ha₂rB'
      obtain ⟨hb₁l', hr'b₂⟩ := hB_gap_bounds hgap_B' hx'_lB' hx'_rB' (le_max_right _ _)
        (max_le hv_le_b₂ hb₁₂)
      have ⟨hbr_L', _, hbr_str'⟩ := hB_bridge hgap_B' hb₁l' hr'b₂ hlB'v ha₂rB' (by linarith)
      by_cases hbu : b₁ ≤ u
      · obtain ⟨lB, rB, hgap_B, hlBa, hurB⟩ := by_contra fun hnot ↦ hI1 ⟨hbu, hnot⟩
        let x := max a₁ b₁
        obtain ⟨hb₁l, hrb₂⟩ := hB_gap_bounds hgap_B (hlBa.trans_le (le_max_left _ _))
          ((max_le huv_in.1 hbu).trans_lt hurB) (le_max_right _ _) (max_le ha₁b₂ hb₁₂)
        have ⟨_, _, hbr_str⟩ := hB_bridge hgap_B hb₁l hrb₂ hlBa hurB (by linarith)
        have hne_gaps : (lB, rB) ≠ (lB', rB') := fun heq ↦ by
          have hr'_eq : rB = rB' := congrArg Prod.snd heq
          exact hnotB ⟨lB, rB, hgap_B, hlBa, hr'_eq ▸ ha₂rB'⟩
        have hdisj := isBoundedGap_disjoint hgap_B hgap_B' hne_gaps
        have hrB_le_lB' : rB ≤ lB' := by
          by_contra hgt
          have hlB'_lt_rB : lB' < rB := not_le.mp hgt
          have hlB_lt_rB' : lB < rB' := by linarith [huv.1]
          let m := (max lB lB' + min rB rB') / 2
          have hm_lt : max lB lB' < min rB rB' :=
            max_lt (lt_min hgap_B.1 hlB_lt_rB') (lt_min hlB'_lt_rB hgap_B'.1)
          have hm_gt : max lB lB' < m := by dsimp [m]; linarith
          have hm_lt' : m < min rB rB' := by dsimp [m]; linarith
          exact hdisj.notMem_of_mem_left
            ⟨(le_max_left lB lB').trans_lt hm_gt, hm_lt'.trans_le (min_le_left rB rB')⟩
            ⟨(le_max_right lB lB').trans_lt hm_gt, hm_lt'.trans_le (min_le_right rB rB')⟩
        rcases le_total (rB - lB) (rB' - lB') with hcmp | hcmp
        · have hsep := ((hTB.2 lB rB hgap_B).2.2 lB' rB' hgap_B' hrB_le_lB' hcmp)
          linarith
        · have hsep := ((hTB.2 lB' rB' hgap_B').1.2 lB rB hgap_B hrB_le_lB' hcmp)
          linarith
      · have hb₁_gt_u : u < b₁ := not_le.mp hbu
        linarith [hlB'v]

private theorem newhouse_approx {A B : Set ℝ} (hA_comp : IsCompact A) (hB_comp : IsCompact B)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) {τA τB : ℝ} (hτA : 0 < τA) (hτB : 0 < τB)
    (hprod : 1 ≤ τA * τB) (hTA : HasThickness A τA) (hTB : HasThickness B τB)
    (hAB : sInf A ≤ sSup B) (hBA : sInf B ≤ sSup A)
    (hA_not_in : ∀ u v : ℝ, IsBoundedGap B u v → ¬ (A ⊆ Set.Ioo u v))
    (hB_not_in : ∀ u v : ℝ, IsBoundedGap A u v → ¬ (B ⊆ Set.Ioo u v))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ xA ∈ A, ∃ xB ∈ B, |xA - xB| < 2 * δ := by
  classical
  let GA := {p : ℝ × ℝ | IsBoundedGap A p.1 p.2 ∧ δ ≤ p.2 - p.1}
  let GB := {p : ℝ × ℝ | IsBoundedGap B p.1 p.2 ∧ δ ≤ p.2 - p.1}
  have hGA_fin : GA.Finite := finite_isBoundedGap_length_ge hA_comp hδ
  have hGB_fin : GB.Finite := finite_isBoundedGap_length_ge hB_comp hδ
  let S_all : Finset (Bool × (ℝ × ℝ)) :=
    (hGA_fin.toFinset.image fun p ↦ (false, p)) ∪ (hGB_fin.toFinset.image fun p ↦ (true, p))
  have hS_mem : ∀ g : Bool × (ℝ × ℝ), g ∈ S_all ↔
      ((g.1 = false → IsBoundedGap A g.2.1 g.2.2) ∧
        (g.1 = true → IsBoundedGap B g.2.1 g.2.2) ∧ δ ≤ g.2.2 - g.2.1) := fun g ↦ by
    simp only [S_all, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, GA, GB]
    constructor
    · rintro (⟨p, ⟨hp, hlen⟩, rfl⟩ | ⟨p, ⟨hp, hlen⟩, rfl⟩)
      · exact ⟨fun _ ↦ hp, fun h ↦ by contradiction, hlen⟩
      · exact ⟨fun h ↦ by contradiction, fun _ ↦ hp, hlen⟩
    · rintro ⟨hA, hB, hlen⟩
      cases hb : g.1
      · exact Or.inl ⟨g.2, ⟨hA hb, hlen⟩, Prod.ext hb.symm rfl⟩
      · exact Or.inr ⟨g.2, ⟨hB hb, hlen⟩, Prod.ext hb.symm rfl⟩
  let inside (a₁ a₂ b₁ b₂ : ℝ) (g : Bool × (ℝ × ℝ)) : Prop :=
    if g.1 then b₁ ≤ g.2.1 ∧ g.2.2 ≤ b₂ else a₁ ≤ g.2.1 ∧ g.2.2 ≤ a₂
  have h_ind : ∀ (n : ℕ) (M a₁ a₂ b₁ b₂ : ℝ),
      (S_all.filter (inside a₁ a₂ b₁ b₂)).card = n →
      (∀ g ∈ S_all.filter (inside a₁ a₂ b₁ b₂), g.2.2 - g.2.1 ≤ M) →
      NewhouseState A B M a₁ a₂ b₁ b₂ →
      ∃ a₁' a₂' b₁' b₂',
        a₁' ≤ a₂' ∧ a₁' ∈ A ∧ a₂' ∈ A ∧
        b₁' ≤ b₂' ∧ b₁' ∈ B ∧ b₂' ∈ B ∧
        a₁' ≤ b₂' ∧ b₁' ≤ a₂' ∧
        (∀ u v : ℝ, IsBoundedGap A u v → a₁' ≤ u → v ≤ a₂' → v - u < δ) ∧
        (∀ u v : ℝ, IsBoundedGap B u v → b₁' ≤ u → v ≤ b₂' → v - u < δ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro M a₁ a₂ b₁ b₂ hcard hM hSt
      let U := S_all.filter (inside a₁ a₂ b₁ b₂)
      have hsub_gen : ∀ {g : Bool × (ℝ × ℝ)}, g ∈ U →
          ∀ a₁' a₂' b₁' b₂' : ℝ,
            a₁ ≤ a₁' → a₂' ≤ a₂ → b₁ ≤ b₁' → b₂' ≤ b₂ →
            ¬ inside a₁' a₂' b₁' b₂' g →
            S_all.filter (inside a₁' a₂' b₁' b₂') ⊆ U.erase g := by
        intro g _ a₁' a₂' b₁' b₂' ha1 ha2 hb1 hb2 hg_out g' hg'
        rw [Finset.mem_erase, Finset.mem_filter]
        obtain ⟨hg'S, hg'in⟩ := Finset.mem_filter.mp hg'
        refine ⟨fun heq ↦ hg_out (heq ▸ hg'in), hg'S, ?_⟩
        cases hb' : g'.1 <;>
          simp only [inside, hb', Bool.false_eq_true, ↓reduceIte] at hg'in ⊢
        · exact ⟨ha1.trans hg'in.1, hg'in.2.trans ha2⟩
        · exact ⟨hb1.trans hg'in.1, hg'in.2.trans hb2⟩
      by_cases hU_ne : U.Nonempty
      · obtain ⟨g, hg_mem, hg_max⟩ := U.exists_max_image (fun g ↦ g.2.2 - g.2.1) hU_ne
        have hg_S : g ∈ S_all := (Finset.mem_filter.mp hg_mem).1
        have hg_in : inside a₁ a₂ b₁ b₂ g := (Finset.mem_filter.mp hg_mem).2
        have hg_prop := (hS_mem g).mp hg_S
        let d := g.2.2 - g.2.1
        have hd_le_M : d ≤ M := hM g hg_mem
        have hSt_d : NewhouseState A B d a₁ a₂ b₁ b₂ := newhouseState_anti hd_le_M hSt
        cases hb : g.1
        · have hg_gap : IsBoundedGap A g.2.1 g.2.2 := hg_prop.1 hb
          have hg_bounds : a₁ ≤ g.2.1 ∧ g.2.2 ≤ a₂ := by
            simpa [inside, hb] using hg_in
          have hmaxB : ∀ u' v' : ℝ, IsBoundedGap B u' v' → b₁ ≤ u' → v' ≤ b₂ → δ ≤ v' - u' →
              v' - u' ≤ d := by
            intro u' v' hgap' hb₁' hvb₂' hlen'
            have hmem' : (true, (u', v')) ∈ U := Finset.mem_filter.mpr
              ⟨(hS_mem (true, (u', v'))).mpr ⟨fun h ↦ by contradiction, fun _ ↦ hgap', hlen'⟩,
                by simp [inside, hb₁', hvb₂']⟩
            exact hg_max (true, (u', v')) hmem'
          rcases newhouse_step_left hτB hprod hTA hTB hg_gap hg_bounds hg_prop.2.2 hmaxB
              hSt_d with hL | hR
          · have hsub := hsub_gen hg_mem a₁ g.2.1 b₁ b₂ le_rfl (hg_gap.1.le.trans hg_bounds.2)
              le_rfl le_rfl (by
                simp only [inside, hb, Bool.false_eq_true, ↓reduceIte]
                exact fun ⟨_, h⟩ ↦ h.not_gt hg_gap.1)
            have hcard_lt : (S_all.filter (inside a₁ g.2.1 b₁ b₂)).card < n := by
              rw [← hcard]
              exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hg_mem)
            refine ih _ hcard_lt d a₁ g.2.1 b₁ b₂ rfl (fun g' hg' ↦ ?_) hL
            exact hg_max g' (Finset.mem_of_mem_erase (hsub hg'))
          · have hsub := hsub_gen hg_mem g.2.2 a₂ b₁ b₂ (hg_bounds.1.trans hg_gap.1.le) le_rfl
              le_rfl le_rfl (by
                simp only [inside, hb, Bool.false_eq_true, ↓reduceIte]
                exact fun ⟨h, _⟩ ↦ h.not_gt hg_gap.1)
            have hcard_lt : (S_all.filter (inside g.2.2 a₂ b₁ b₂)).card < n := by
              rw [← hcard]
              exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hg_mem)
            refine ih _ hcard_lt d g.2.2 a₂ b₁ b₂ rfl (fun g' hg' ↦ ?_) hR
            exact hg_max g' (Finset.mem_of_mem_erase (hsub hg'))
        · have hg_gap : IsBoundedGap B g.2.1 g.2.2 := hg_prop.2.1 hb
          have hg_bounds : b₁ ≤ g.2.1 ∧ g.2.2 ≤ b₂ := by
            simpa [inside, hb] using hg_in
          have hmaxA : ∀ u' v' : ℝ, IsBoundedGap A u' v' → a₁ ≤ u' → v' ≤ a₂ → δ ≤ v' - u' →
              v' - u' ≤ d := by
            intro u' v' hgap' ha₁' hva₂' hlen'
            have hmem' : (false, (u', v')) ∈ U := Finset.mem_filter.mpr
              ⟨(hS_mem (false, (u', v'))).mpr ⟨fun _ ↦ hgap', fun h ↦ by contradiction, hlen'⟩,
                by simp [inside, ha₁', hva₂']⟩
            exact hg_max (false, (u', v')) hmem'
          rcases newhouse_step_left hτA (by rw [mul_comm]; exact hprod) hTB hTA hg_gap
              hg_bounds hg_prop.2.2 hmaxA (newhouseState_symm hSt_d) with hL | hR
          · have hsub := hsub_gen hg_mem a₁ a₂ b₁ g.2.1 le_rfl le_rfl le_rfl
              (hg_gap.1.le.trans hg_bounds.2) (by
                simp only [inside, hb, ↓reduceIte]
                exact fun ⟨_, h⟩ ↦ h.not_gt hg_gap.1)
            have hcard_lt : (S_all.filter (inside a₁ a₂ b₁ g.2.1)).card < n := by
              rw [← hcard]
              exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hg_mem)
            refine ih _ hcard_lt d a₁ a₂ b₁ g.2.1 rfl (fun g' hg' ↦ ?_)
              (newhouseState_symm hL)
            exact hg_max g' (Finset.mem_of_mem_erase (hsub hg'))
          · have hsub := hsub_gen hg_mem a₁ a₂ g.2.2 b₂ le_rfl le_rfl
              (hg_bounds.1.trans hg_gap.1.le) le_rfl (by
                simp only [inside, hb, ↓reduceIte]
                exact fun ⟨h, _⟩ ↦ h.not_gt hg_gap.1)
            have hcard_lt : (S_all.filter (inside a₁ a₂ g.2.2 b₂)).card < n := by
              rw [← hcard]
              exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hg_mem)
            refine ih _ hcard_lt d a₁ a₂ g.2.2 b₂ rfl (fun g' hg' ↦ ?_)
              (newhouseState_symm hR)
            exact hg_max g' (Finset.mem_of_mem_erase (hsub hg'))
      · rw [Finset.not_nonempty_iff_eq_empty] at hU_ne
        refine ⟨a₁, a₂, b₁, b₂, hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1,
          hSt.2.2.2.2.2.1, hSt.2.2.2.2.2.2.1, hSt.2.2.2.2.2.2.2.1, ?_, ?_⟩
        · intro u v hgap ha₁u hva₂
          by_contra hge
          have hmem : (false, (u, v)) ∈ U := Finset.mem_filter.mpr
            ⟨(hS_mem (false, (u, v))).mpr ⟨fun _ ↦ hgap, fun h ↦ by contradiction, not_lt.mp hge⟩,
              by simp [inside, ha₁u, hva₂]⟩
          rw [hU_ne] at hmem
          exact Finset.notMem_empty _ hmem
        · intro u v hgap hb₁u hvb₂
          by_contra hge
          have hmem : (true, (u, v)) ∈ U := Finset.mem_filter.mpr
            ⟨(hS_mem (true, (u, v))).mpr ⟨fun h ↦ by contradiction, fun _ ↦ hgap, not_lt.mp hge⟩,
              by simp [inside, hb₁u, hvb₂]⟩
          rw [hU_ne] at hmem
          exact Finset.notMem_empty _ hmem
  let M₀ := (sSup A - sInf A) + (sSup B - sInf B) + 1
  have hM₀ : ∀ g ∈ S_all.filter (inside (sInf A) (sSup A) (sInf B) (sSup B)),
      g.2.2 - g.2.1 ≤ M₀ := by
    intro g hg
    have hg_in := (Finset.mem_filter.mp hg).2
    have ha_le : 0 ≤ sSup A - sInf A :=
      sub_nonneg.mpr (csInf_le_csSup hA_ne hA_comp.bddBelow hA_comp.bddAbove)
    have hb_le : 0 ≤ sSup B - sInf B :=
      sub_nonneg.mpr (csInf_le_csSup hB_ne hB_comp.bddBelow hB_comp.bddAbove)
    cases hb : g.1 <;>
      simp only [inside, hb, Bool.false_eq_true, ↓reduceIte] at hg_in
    · linarith
    · linarith
  have hSt₀ : NewhouseState A B M₀ (sInf A) (sSup A) (sInf B) (sSup B) := by
    refine ⟨csInf_le_csSup hA_ne hA_comp.bddBelow hA_comp.bddAbove,
      hA_comp.sInf_mem hA_ne, hA_comp.sSup_mem hA_ne,
      csInf_le_csSup hB_ne hB_comp.bddBelow hB_comp.bddAbove,
      hB_comp.sInf_mem hB_ne, hB_comp.sSup_mem hB_ne, hAB, hBA, ?_, ?_,
      Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
    · rintro ⟨u, v, hgap, hu, hv⟩
      exact hA_not_in u v hgap fun x hx ↦
        ⟨hu.trans_le (csInf_le hA_comp.bddBelow hx), (le_csSup hA_comp.bddAbove hx).trans_lt hv⟩
    · rintro ⟨u, v, hgap, hu, hv⟩
      exact hB_not_in u v hgap fun x hx ↦
        ⟨hu.trans_le (csInf_le hB_comp.bddBelow hx), (le_csSup hB_comp.bddAbove hx).trans_lt hv⟩
  obtain ⟨a₁, a₂, b₁, b₂, ha₁₂, ha₁A, ha₂A, hb₁₂, hb₁B, hb₂B, ha₁b₂, hb₁a₂, hgapA, hgapB⟩ :=
    h_ind _ M₀ (sInf A) (sSup A) (sInf B) (sSup B) rfl hM₀ hSt₀
  let x := max a₁ b₁
  have hx_A_Icc : x ∈ Set.Icc (sInf A) (sSup A) :=
    ⟨(csInf_le hA_comp.bddBelow ha₁A).trans (le_max_left _ _),
      (max_le ha₁₂ hb₁a₂).trans (le_csSup hA_comp.bddAbove ha₂A)⟩
  have hx_B_Icc : x ∈ Set.Icc (sInf B) (sSup B) :=
    ⟨(csInf_le hB_comp.bddBelow hb₁B).trans (le_max_right _ _),
      (max_le ha₁b₂ hb₁₂).trans (le_csSup hB_comp.bddAbove hb₂B)⟩
  have hexA : ∃ xA ∈ A, |xA - x| < δ := by
    by_cases hxA : x ∈ A
    · exact ⟨x, hxA, by simpa using hδ⟩
    · obtain ⟨u, v, hgap, hux, hxv⟩ := exists_isBoundedGap_of_notMem hA_comp hA_ne hx_A_Icc hxA
      have ha₁u : a₁ ≤ u := by
        by_contra hlt
        exact hgap.2.2.2.notMem_of_mem_left ⟨not_le.mp hlt, (le_max_left _ _).trans_lt hxv⟩ ha₁A
      have hva₂ : v ≤ a₂ := by
        by_contra hlt
        exact hgap.2.2.2.notMem_of_mem_left ⟨hux.trans_le (max_le ha₁₂ hb₁a₂), not_le.mp hlt⟩ ha₂A
      have hlt_δ := hgapA u v hgap ha₁u hva₂
      refine ⟨u, hgap.2.1, ?_⟩
      rw [abs_of_neg (sub_neg.mpr hux), neg_sub]
      linarith
  have hexB : ∃ xB ∈ B, |xB - x| < δ := by
    by_cases hxB : x ∈ B
    · exact ⟨x, hxB, by simpa using hδ⟩
    · obtain ⟨u, v, hgap, hux, hxv⟩ := exists_isBoundedGap_of_notMem hB_comp hB_ne hx_B_Icc hxB
      have hb₁u : b₁ ≤ u := by
        by_contra hlt
        exact hgap.2.2.2.notMem_of_mem_left ⟨not_le.mp hlt, (le_max_right _ _).trans_lt hxv⟩ hb₁B
      have hvb₂ : v ≤ b₂ := by
        by_contra hlt
        exact hgap.2.2.2.notMem_of_mem_left ⟨hux.trans_le (max_le ha₁b₂ hb₁₂), not_le.mp hlt⟩ hb₂B
      have hlt_δ := hgapB u v hgap hb₁u hvb₂
      refine ⟨u, hgap.2.1, ?_⟩
      rw [abs_of_neg (sub_neg.mpr hux), neg_sub]
      linarith
  obtain ⟨xA, hxA, hxA_dist⟩ := hexA
  obtain ⟨xB, hxB, hxB_dist⟩ := hexB
  refine ⟨xA, hxA, xB, hxB, ?_⟩
  calc |xA - xB| = |(xA - x) - (xB - x)| := by ring_nf
    _ ≤ |xA - x| + |xB - x| := abs_sub _ _
    _ < δ + δ := add_lt_add hxA_dist hxB_dist
    _ = 2 * δ := by ring

/-- **Newhouse's gap lemma**: if nonempty compact sets $A, B \subseteq \mathbb{R}$ have
Newhouse thicknesses $\tau_A, \tau_B > 0$ with $\tau_A \tau_B \ge 1$, neither lies in an unbounded
gap of the other ($\inf A \le \sup B$ and $\inf B \le \sup A$), and neither lies inside a single
bounded gap of the other, then $A \cap B \neq \emptyset$. -/
theorem newhouse_gap_lemma {A B : Set ℝ} (hA_comp : IsCompact A) (hB_comp : IsCompact B)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) {τA τB : ℝ} (hτA : 0 < τA) (hτB : 0 < τB)
    (hprod : 1 ≤ τA * τB) (hTA : HasThickness A τA) (hTB : HasThickness B τB)
    (hAB : sInf A ≤ sSup B) (hBA : sInf B ≤ sSup A)
    (hA_not_in : ∀ u v : ℝ, IsBoundedGap B u v → ¬ (A ⊆ Set.Ioo u v))
    (hB_not_in : ∀ u v : ℝ, IsBoundedGap A u v → ¬ (B ⊆ Set.Ioo u v)) :
    (A ∩ B).Nonempty := by
  have hcomp_prod : IsCompact (A ×ˢ B) := hA_comp.prod hB_comp
  have hne_prod : (A ×ˢ B).Nonempty := hA_ne.prod hB_ne
  have hcont : Continuous (fun p : ℝ × ℝ ↦ |p.1 - p.2|) :=
    continuous_abs.comp (continuous_fst.sub continuous_snd)
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ := hcomp_prod.exists_isMinOn hne_prod hcont.continuousOn
  by_cases hzero : |x₀ - y₀| = 0
  · have heq : x₀ = y₀ := sub_eq_zero.mp (abs_eq_zero.mp hzero)
    exact ⟨x₀, hx₀, heq ▸ hy₀⟩
  · have hpos : 0 < |x₀ - y₀| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hzero)
    obtain ⟨xA, hxA, xB, hxB, hlt⟩ := newhouse_approx hA_comp hB_comp hA_ne hB_ne hτA hτB hprod
      hTA hTB hAB hBA hA_not_in hB_not_in (δ := |x₀ - y₀| / 2) (half_pos hpos)
    have hle : |x₀ - y₀| ≤ |xA - xB| := hmin (Set.mk_mem_prod hxA hxB)
    linarith

end LambdaScaleSumset

end PaperLib.MeasureTheory
