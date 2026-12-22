module

public import PaperLib.Order.Interval.QuotientBiorder
public import PaperLib.Order.Monotone.DebreuRepresentation

/-!
# Numerical Biorder Representations, Contour Continuity, and Countable Trace Density

This module develops strict ($<$) and weak ($\le$) real-valued numerical representations of
heterogeneous binary relations $r : A \to X \to \mathrm{Prop}$, one-sided and joint continuous
biorder representability between topological spaces, Doignon--Ducamp--Falmagne strict density in
the disjoint union $A \oplus X$, Nakamura joint density in $A \times X$, and construction of
countable strictly dense subsets from countable trace quotients $A / {\sim^*}$ and
$X / {\sim^{**}}$. All results are proved under standard Lean axioms.

## Main declarations

- `Order.RepresentsBiorder`, `Order.IsBiorderRepresentable`, `Order.RepresentsBiorderLe`:
  strict ($u(a) < v(x)$) and weak ($u(a) \le v(x)$) numerical biorder representations, Ferrers
  soundness, weak and strict trace monotonicity, dual-complement duality, strictly monotone
  post-composition (`Order.RepresentsBiorder.comp_strictMono`,
  `Order.RepresentsBiorderLe.comp_strictMono`), and open unit-interval $(0, 1)$ rescaling.
- `Order.IsContRepresentableLeft`, `Order.IsContRepresentableRight`,
  `Order.IsContRepresentableBiorder`: left, right, and joint continuous biorder representability
  on topological spaces, contour-openness consequences (`Order.IsLeftContinuousRel`,
  `Order.IsRightContinuousRel`, `Order.IsBicontinuousRel`), and $(0, 1)$-valued rescaling.
- `Order.IsStrictlyDenseBiorder`, `Order.IsJointlyDenseBiorder`,
  `Order.IsJointlyDenseBiorder.isStrictlyDenseBiorder_union`: Doignon--Ducamp--Falmagne strict
  density in $A \oplus X$, Nakamura joint density in $A \times X$, subset monotonicity, and
  reduction from joint density to strict density.
- `Order.exists_countable_isStrictlyDenseBiorder_of_countable_leftQuotient`,
  `Order.exists_countable_isStrictlyDenseBiorder_of_countable_rightQuotient`: sufficiency of a
  countable left or right trace quotient for admitting a countable strictly dense subset.

## References

* Asier Estevan Muguerza, *A new approach on distributed systems: orderings and
  representability*, arXiv:2306.16888 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Order

/-! ### Strict and weak numerical biorder representations -/

section BiorderRepresentations

variable {A X A' X' : Type*}

/-- A pair of real-valued functions $u : A \to \mathbb{R}$ and $v : X \to \mathbb{R}$ represents a
relation $r : A \to X \to \mathrm{Prop}$ as a biorder (with respect to $<$) if
$r(a, x) \iff u(a) < v(x)$ for all $a \in A$ and $x \in X$. -/
def RepresentsBiorder (r : A → X → Prop) (u : A → ℝ) (v : X → ℝ) : Prop :=
  ∀ a : A, ∀ x : X, r a x ↔ u a < v x

/-- Definitional equality expanding `Order.RepresentsBiorder`. -/
theorem representsBiorder_def (r : A → X → Prop) (u : A → ℝ) (v : X → ℝ) :
    RepresentsBiorder r u v = ∀ a : A, ∀ x : X, r a x ↔ u a < v x := by rfl

/-- Pointwise characterization of `Order.RepresentsBiorder`. -/
@[grind =] theorem representsBiorder_iff {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ} :
    RepresentsBiorder r u v ↔ ∀ a : A, ∀ x : X, r a x ↔ u a < v x := by rfl

/-- Pointwise relation equivalence extracted from `Order.RepresentsBiorder`. -/
theorem RepresentsBiorder.rel_iff {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (h : RepresentsBiorder r u v) (a : A) (x : X) : r a x ↔ u a < v x := h a x

/-- Flipping a strict biorder representation $(u, v)$ of $r$ yields a strict representation
$(-v, -u)$ of `flip r`. -/
theorem RepresentsBiorder.flip {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (h : RepresentsBiorder r u v) :
    RepresentsBiorder (flip r) (fun x ↦ -v x) (fun a ↦ -u a) :=
  fun x a ↦ (h a x).trans neg_lt_neg_iff.symm

/-- Every relation admitting a strict numerical representation $r(a, x) \iff u(a) < v(x)$ satisfies
the Ferrers biorder condition. -/
theorem RepresentsBiorder.isBiorder {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (h : RepresentsBiorder r u v) : IsBiorder r := by
  rw [isBiorder_iff]
  intro a b x y hax hby
  have h1 : u a < v x := (h a x).mp hax
  have h2 : u b < v y := (h b y).mp hby
  rcases le_total (u a) (u b) with hab | hba
  · exact Or.inl ((h a y).mpr (lt_of_le_of_lt hab h2))
  · exact Or.inr ((h b x).mpr (lt_of_le_of_lt hba h1))

/-- Under `Order.RepresentsBiorder r u v`, $u(a) \le u(b)$ implies `Order.weakLeftTrace r a b`. -/
theorem RepresentsBiorder.weakLeftTrace_of_le {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (h : RepresentsBiorder r u v) {a b : A} (hab : u a ≤ u b) : weakLeftTrace r a b :=
  weakLeftTrace_iff_forall.mpr fun z hbz ↦ (h a z).mpr (lt_of_le_of_lt hab ((h b z).mp hbz))

/-- Under `Order.RepresentsBiorder r u v`, $v(x) \le v(y)$ implies
`Order.weakRightTrace r x y`. -/
theorem RepresentsBiorder.weakRightTrace_of_le {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (h : RepresentsBiorder r u v) {x y : X} (hxy : v x ≤ v y) : weakRightTrace r x y :=
  weakRightTrace_iff_forall.mpr fun c hcx ↦ (h c y).mpr (lt_of_lt_of_le ((h c x).mp hcx) hxy)

/-- Under `Order.RepresentsBiorder r u v`, `Order.leftTrace r a b` forces $u(a) < u(b)$. -/
theorem RepresentsBiorder.lt_of_leftTrace {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (h : RepresentsBiorder r u v) {a b : A} (hab : leftTrace r a b) : u a < u b := by
  obtain ⟨z, haz, hnbz⟩ := leftTrace_iff.mp hab
  exact lt_of_lt_of_le ((h a z).mp haz) (not_lt.mp (mt (h b z).mpr hnbz))

/-- Under `Order.RepresentsBiorder r u v`, `Order.rightTrace r x y` forces $v(x) < v(y)$. -/
theorem RepresentsBiorder.lt_of_rightTrace {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (h : RepresentsBiorder r u v) {x y : X} (hxy : rightTrace r x y) : v x < v y := by
  obtain ⟨c, hncx, hcy⟩ := rightTrace_iff.mp hxy
  exact lt_of_le_of_lt (not_lt.mp (mt (h c x).mpr hncx)) ((h c y).mp hcy)

/-- Post-composing both scales with a strictly increasing map $\varphi : \mathbb{R} \to \mathbb{R}$
preserves `Order.RepresentsBiorder`. -/
theorem RepresentsBiorder.comp_strictMono {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    {φ : ℝ → ℝ} (h : RepresentsBiorder r u v) (hφ : StrictMono φ) :
    RepresentsBiorder r (φ ∘ u) (φ ∘ v) :=
  fun a x ↦ (h a x).trans hφ.lt_iff_lt.symm

/-- Post-composing a strict biorder representation with `Order.unitOpenScale` yields a
$(0, 1)$-valued strict biorder representation. -/
theorem RepresentsBiorder.unitOpenScale_comp {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (h : RepresentsBiorder r u v) :
    RepresentsBiorder r (unitOpenScale ∘ u) (unitOpenScale ∘ v) :=
  h.comp_strictMono strictMono_unitOpenScale

/-- A relation $r : A \to X \to \mathrm{Prop}$ is representable as a biorder (with respect to $<$)
if there exist $u : A \to \mathbb{R}$ and $v : X \to \mathbb{R}$ satisfying
`Order.RepresentsBiorder r u v`. -/
def IsBiorderRepresentable (r : A → X → Prop) : Prop :=
  ∃ u : A → ℝ, ∃ v : X → ℝ, RepresentsBiorder r u v

/-- Definitional equality expanding `Order.IsBiorderRepresentable`. -/
theorem isBiorderRepresentable_def (r : A → X → Prop) :
    IsBiorderRepresentable r = ∃ u : A → ℝ, ∃ v : X → ℝ, RepresentsBiorder r u v := by rfl

/-- Existential characterization of `Order.IsBiorderRepresentable`. -/
@[grind =] theorem isBiorderRepresentable_iff {r : A → X → Prop} :
    IsBiorderRepresentable r ↔ ∃ u : A → ℝ, ∃ v : X → ℝ, RepresentsBiorder r u v := by rfl

/-- Packaging a concrete pair $(u, v)$ into `Order.IsBiorderRepresentable`. -/
theorem RepresentsBiorder.isBiorderRepresentable {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (h : RepresentsBiorder r u v) : IsBiorderRepresentable r := ⟨u, v, h⟩

/-- Every representable relation satisfies the Ferrers biorder condition. -/
theorem IsBiorderRepresentable.isBiorder {r : A → X → Prop} (h : IsBiorderRepresentable r) :
    IsBiorder r := by
  obtain ⟨_, _, huv⟩ := h
  exact huv.isBiorder

/-- Flipping a representable biorder yields a representable converse biorder. -/
theorem IsBiorderRepresentable.flip {r : A → X → Prop} (h : IsBiorderRepresentable r) :
    IsBiorderRepresentable (flip r) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨_, _, huv.flip⟩

/-- Converse invariance of `Order.IsBiorderRepresentable` under `flip`. -/
@[simp, grind =] theorem isBiorderRepresentable_flip_iff {r : A → X → Prop} :
    IsBiorderRepresentable (flip r) ↔ IsBiorderRepresentable r :=
  ⟨fun h ↦ h.flip, fun h ↦ h.flip⟩

/-- Pulling back a representable biorder along arbitrary maps $f : A' \to A$ and $g : X' \to X$
preserves `Order.IsBiorderRepresentable`. -/
theorem IsBiorderRepresentable.comap {r : A → X → Prop} (h : IsBiorderRepresentable r)
    (f : A' → A) (g : X' → X) : IsBiorderRepresentable (fun a' x' ↦ r (f a') (g x')) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u ∘ f, v ∘ g, fun a' x' ↦ huv (f a') (g x')⟩

/-- A pair of real-valued functions $u : A \to \mathbb{R}$ and $v : X \to \mathbb{R}$ represents a
relation $r : A \to X \to \mathrm{Prop}$ with respect to $\le$ if $r(a, x) \iff u(a) \le v(x)$ for
all $a \in A$ and $x \in X$. -/
def RepresentsBiorderLe (r : A → X → Prop) (u : A → ℝ) (v : X → ℝ) : Prop :=
  ∀ a : A, ∀ x : X, r a x ↔ u a ≤ v x

/-- Definitional equality expanding `Order.RepresentsBiorderLe`. -/
theorem representsBiorderLe_def (r : A → X → Prop) (u : A → ℝ) (v : X → ℝ) :
    RepresentsBiorderLe r u v = ∀ a : A, ∀ x : X, r a x ↔ u a ≤ v x := by rfl

/-- Pointwise characterization of `Order.RepresentsBiorderLe`. -/
@[grind =] theorem representsBiorderLe_iff {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ} :
    RepresentsBiorderLe r u v ↔ ∀ a : A, ∀ x : X, r a x ↔ u a ≤ v x := by rfl

/-- Pointwise relation equivalence extracted from `Order.RepresentsBiorderLe`. -/
theorem RepresentsBiorderLe.rel_iff {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (h : RepresentsBiorderLe r u v) (a : A) (x : X) : r a x ↔ u a ≤ v x := h a x

/-- Flipping a weak biorder representation $(u, v)$ of $r$ yields a weak representation
$(-v, -u)$ of `flip r`. -/
theorem RepresentsBiorderLe.flip {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (h : RepresentsBiorderLe r u v) :
    RepresentsBiorderLe (flip r) (fun x ↦ -v x) (fun a ↦ -u a) :=
  fun x a ↦ (h a x).trans neg_le_neg_iff.symm

/-- Every relation representable with respect to $\le$ satisfies the Ferrers biorder condition. -/
theorem RepresentsBiorderLe.isBiorder {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (h : RepresentsBiorderLe r u v) : IsBiorder r := by
  rw [isBiorder_iff]
  intro a b x y hax hby
  have h1 : u a ≤ v x := (h a x).mp hax
  have h2 : u b ≤ v y := (h b y).mp hby
  rcases le_total (u a) (u b) with hab | hba
  · exact Or.inl ((h a y).mpr (hab.trans h2))
  · exact Or.inr ((h b x).mpr (hba.trans h1))

/-- Under `Order.RepresentsBiorderLe r u v`, $u(a) \le u(b)$ implies
`Order.weakLeftTrace r a b`. -/
theorem RepresentsBiorderLe.weakLeftTrace_of_le {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (h : RepresentsBiorderLe r u v) {a b : A} (hab : u a ≤ u b) : weakLeftTrace r a b :=
  weakLeftTrace_iff_forall.mpr fun z hbz ↦ (h a z).mpr (hab.trans ((h b z).mp hbz))

/-- Under `Order.RepresentsBiorderLe r u v`, $v(x) \le v(y)$ implies
`Order.weakRightTrace r x y`. -/
theorem RepresentsBiorderLe.weakRightTrace_of_le {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (h : RepresentsBiorderLe r u v) {x y : X} (hxy : v x ≤ v y) : weakRightTrace r x y :=
  weakRightTrace_iff_forall.mpr fun c hcx ↦ (h c y).mpr (((h c x).mp hcx).trans hxy)

/-- Under `Order.RepresentsBiorderLe r u v`, `Order.leftTrace r a b` forces $u(a) < u(b)$. -/
theorem RepresentsBiorderLe.lt_of_leftTrace {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (h : RepresentsBiorderLe r u v) {a b : A} (hab : leftTrace r a b) : u a < u b := by
  obtain ⟨z, haz, hnbz⟩ := leftTrace_iff.mp hab
  exact lt_of_le_of_lt ((h a z).mp haz) (not_le.mp (mt (h b z).mpr hnbz))

/-- Under `Order.RepresentsBiorderLe r u v`, `Order.rightTrace r x y` forces $v(x) < v(y)$. -/
theorem RepresentsBiorderLe.lt_of_rightTrace {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (h : RepresentsBiorderLe r u v) {x y : X} (hxy : rightTrace r x y) : v x < v y := by
  obtain ⟨c, hncx, hcy⟩ := rightTrace_iff.mp hxy
  exact lt_of_lt_of_le (not_le.mp (mt (h c x).mpr hncx)) ((h c y).mp hcy)

/-- Post-composing both scales with a strictly increasing map $\varphi : \mathbb{R} \to \mathbb{R}$
preserves `Order.RepresentsBiorderLe`. -/
theorem RepresentsBiorderLe.comp_strictMono {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    {φ : ℝ → ℝ} (h : RepresentsBiorderLe r u v) (hφ : StrictMono φ) :
    RepresentsBiorderLe r (φ ∘ u) (φ ∘ v) :=
  fun a x ↦ (h a x).trans hφ.le_iff_le.symm

/-- Post-composing a weak biorder representation with `Order.unitOpenScale` yields a
$(0, 1)$-valued weak biorder representation. -/
theorem RepresentsBiorderLe.unitOpenScale_comp {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ}
    (h : RepresentsBiorderLe r u v) :
    RepresentsBiorderLe r (unitOpenScale ∘ u) (unitOpenScale ∘ v) :=
  h.comp_strictMono strictMono_unitOpenScale

/-- Dual-complement duality: $(v, u)$ represents `Order.biorderDualCompl r` with respect to $\le$
if and only if $(u, v)$ represents $r$ with respect to $<$. -/
@[simp, grind =] theorem representsBiorderLe_biorderDualCompl_iff
    {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ} :
    RepresentsBiorderLe (biorderDualCompl r) v u ↔ RepresentsBiorder r u v := by
  rw [representsBiorderLe_iff, representsBiorder_iff]
  refine ⟨fun h a x ↦ ?_, fun h x a ↦ ?_⟩
  · rw [← Classical.not_not (a := r a x), ← biorderDualCompl_iff, h x a, not_le]
  · rw [biorderDualCompl_iff, h a x, not_lt]

/-- Dual-complement duality: $(v, u)$ represents `Order.biorderDualCompl r` with respect to $<$
if and only if $(u, v)$ represents $r$ with respect to $\le$. -/
@[simp, grind =] theorem representsBiorder_biorderDualCompl_iff
    {r : A → X → Prop} {u : A → ℝ} {v : X → ℝ} :
    RepresentsBiorder (biorderDualCompl r) v u ↔ RepresentsBiorderLe r u v := by
  rw [← representsBiorderLe_biorderDualCompl_iff, biorderDualCompl_biorderDualCompl]

end BiorderRepresentations

/-! ### Left, right, and joint continuous biorder representations -/

section ContinuousBiorderRepresentations

/-- A relation $r : A \to X \to \mathrm{Prop}$ is left-continuously representable on a topological
space $A$ if it admits a strict biorder representation $(u, v)$ with $u : A \to \mathbb{R}$
continuous. -/
def IsContRepresentableLeft {A X : Type*} [TopologicalSpace A] (r : A → X → Prop) : Prop :=
  ∃ u : A → ℝ, ∃ v : X → ℝ, Continuous u ∧ RepresentsBiorder r u v

/-- Definitional equality expanding `Order.IsContRepresentableLeft`. -/
theorem isContRepresentableLeft_def {A X : Type*} [TopologicalSpace A] (r : A → X → Prop) :
    IsContRepresentableLeft r =
      ∃ u : A → ℝ, ∃ v : X → ℝ, Continuous u ∧ RepresentsBiorder r u v := by rfl

/-- Existential characterization of `Order.IsContRepresentableLeft`. -/
@[grind =] theorem isContRepresentableLeft_iff {A X : Type*} [TopologicalSpace A]
    {r : A → X → Prop} :
    IsContRepresentableLeft r ↔
      ∃ u : A → ℝ, ∃ v : X → ℝ, Continuous u ∧ RepresentsBiorder r u v := by rfl

/-- Every left-continuously representable relation is representable as a biorder. -/
theorem IsContRepresentableLeft.isBiorderRepresentable {A X : Type*} [TopologicalSpace A]
    {r : A → X → Prop} (h : IsContRepresentableLeft r) : IsBiorderRepresentable r := by
  obtain ⟨u, v, _, huv⟩ := h
  exact ⟨u, v, huv⟩

/-- Every left-continuously representable relation is a biorder. -/
theorem IsContRepresentableLeft.isBiorder {A X : Type*} [TopologicalSpace A]
    {r : A → X → Prop} (h : IsContRepresentableLeft r) : IsBiorder r :=
  h.isBiorderRepresentable.isBiorder

/-- Left-continuous biorder representability implies `Order.IsLeftContinuousRel`. -/
theorem IsContRepresentableLeft.isLeftContinuousRel {A X : Type*} [TopologicalSpace A]
    {r : A → X → Prop} (h : IsContRepresentableLeft r) : IsLeftContinuousRel r := by
  obtain ⟨u, v, hu, huv⟩ := h
  exact isLeftContinuousRel_of_continuous_lt hu huv.rel_iff

/-- Rescaling a left-continuous biorder representation into $(0, 1)$ while preserving continuity
of the left scale. -/
theorem IsContRepresentableLeft.exists_Ioo {A X : Type*} [TopologicalSpace A]
    {r : A → X → Prop} (h : IsContRepresentableLeft r) :
    ∃ u : A → ℝ, ∃ v : X → ℝ, Continuous u ∧ (∀ a, u a ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ x, v x ∈ Set.Ioo (0 : ℝ) 1) ∧ RepresentsBiorder r u v := by
  obtain ⟨u, v, hu, huv⟩ := h
  exact ⟨unitOpenScale ∘ u, unitOpenScale ∘ v, continuous_unitOpenScale.comp hu,
    fun a ↦ unitOpenScale_mem_Ioo (u a), fun x ↦ unitOpenScale_mem_Ioo (v x),
    huv.unitOpenScale_comp⟩

/-- A relation $r : A \to X \to \mathrm{Prop}$ is right-continuously representable on a topological
space $X$ if it admits a strict biorder representation $(u, v)$ with $v : X \to \mathbb{R}$
continuous. -/
def IsContRepresentableRight {A X : Type*} [TopologicalSpace X] (r : A → X → Prop) : Prop :=
  ∃ u : A → ℝ, ∃ v : X → ℝ, Continuous v ∧ RepresentsBiorder r u v

/-- Definitional equality expanding `Order.IsContRepresentableRight`. -/
theorem isContRepresentableRight_def {A X : Type*} [TopologicalSpace X] (r : A → X → Prop) :
    IsContRepresentableRight r =
      ∃ u : A → ℝ, ∃ v : X → ℝ, Continuous v ∧ RepresentsBiorder r u v := by rfl

/-- Existential characterization of `Order.IsContRepresentableRight`. -/
@[grind =] theorem isContRepresentableRight_iff {A X : Type*} [TopologicalSpace X]
    {r : A → X → Prop} :
    IsContRepresentableRight r ↔
      ∃ u : A → ℝ, ∃ v : X → ℝ, Continuous v ∧ RepresentsBiorder r u v := by rfl

/-- Every right-continuously representable relation is representable as a biorder. -/
theorem IsContRepresentableRight.isBiorderRepresentable {A X : Type*} [TopologicalSpace X]
    {r : A → X → Prop} (h : IsContRepresentableRight r) : IsBiorderRepresentable r := by
  obtain ⟨u, v, _, huv⟩ := h
  exact ⟨u, v, huv⟩

/-- Every right-continuously representable relation is a biorder. -/
theorem IsContRepresentableRight.isBiorder {A X : Type*} [TopologicalSpace X]
    {r : A → X → Prop} (h : IsContRepresentableRight r) : IsBiorder r :=
  h.isBiorderRepresentable.isBiorder

/-- Right-continuous biorder representability implies `Order.IsRightContinuousRel`. -/
theorem IsContRepresentableRight.isRightContinuousRel {A X : Type*} [TopologicalSpace X]
    {r : A → X → Prop} (h : IsContRepresentableRight r) : IsRightContinuousRel r := by
  obtain ⟨u, v, hv, huv⟩ := h
  exact isRightContinuousRel_of_continuous_lt hv huv.rel_iff

/-- Rescaling a right-continuous biorder representation into $(0, 1)$ while preserving continuity
of the right scale. -/
theorem IsContRepresentableRight.exists_Ioo {A X : Type*} [TopologicalSpace X]
    {r : A → X → Prop} (h : IsContRepresentableRight r) :
    ∃ u : A → ℝ, ∃ v : X → ℝ, Continuous v ∧ (∀ a, u a ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ x, v x ∈ Set.Ioo (0 : ℝ) 1) ∧ RepresentsBiorder r u v := by
  obtain ⟨u, v, hv, huv⟩ := h
  exact ⟨unitOpenScale ∘ u, unitOpenScale ∘ v, continuous_unitOpenScale.comp hv,
    fun a ↦ unitOpenScale_mem_Ioo (u a), fun x ↦ unitOpenScale_mem_Ioo (v x),
    huv.unitOpenScale_comp⟩

/-- A relation $r : A \to X \to \mathrm{Prop}$ between topological spaces is jointly continuously
representable if it admits a strict biorder representation $(u, v)$ in which both $u$ and $v$ are
continuous. -/
def IsContRepresentableBiorder {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (r : A → X → Prop) : Prop :=
  ∃ u : A → ℝ, ∃ v : X → ℝ, Continuous u ∧ Continuous v ∧ RepresentsBiorder r u v

/-- Definitional equality expanding `Order.IsContRepresentableBiorder`. -/
theorem isContRepresentableBiorder_def {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (r : A → X → Prop) :
    IsContRepresentableBiorder r =
      ∃ u : A → ℝ, ∃ v : X → ℝ, Continuous u ∧ Continuous v ∧ RepresentsBiorder r u v := by rfl

/-- Existential characterization of `Order.IsContRepresentableBiorder`. -/
@[grind =] theorem isContRepresentableBiorder_iff {A X : Type*} [TopologicalSpace A]
    [TopologicalSpace X] {r : A → X → Prop} :
    IsContRepresentableBiorder r ↔
      ∃ u : A → ℝ, ∃ v : X → ℝ, Continuous u ∧ Continuous v ∧ RepresentsBiorder r u v := by rfl

/-- Joint continuous biorder representability implies left-continuous representability. -/
theorem IsContRepresentableBiorder.isContRepresentableLeft {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] {r : A → X → Prop}
    (h : IsContRepresentableBiorder r) : IsContRepresentableLeft r := by
  obtain ⟨u, v, hu, _, huv⟩ := h
  exact ⟨u, v, hu, huv⟩

/-- Joint continuous biorder representability implies right-continuous representability. -/
theorem IsContRepresentableBiorder.isContRepresentableRight {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] {r : A → X → Prop}
    (h : IsContRepresentableBiorder r) : IsContRepresentableRight r := by
  obtain ⟨u, v, _, hv, huv⟩ := h
  exact ⟨u, v, hv, huv⟩

/-- Joint continuous biorder representability implies `Order.IsBiorderRepresentable`. -/
theorem IsContRepresentableBiorder.isBiorderRepresentable {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] {r : A → X → Prop}
    (h : IsContRepresentableBiorder r) : IsBiorderRepresentable r :=
  h.isContRepresentableLeft.isBiorderRepresentable

/-- Every jointly continuously representable relation is a biorder. -/
theorem IsContRepresentableBiorder.isBiorder {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] {r : A → X → Prop}
    (h : IsContRepresentableBiorder r) : IsBiorder r :=
  h.isBiorderRepresentable.isBiorder

/-- Joint continuous biorder representability implies `Order.IsBicontinuousRel`. -/
theorem IsContRepresentableBiorder.isBicontinuousRel {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] {r : A → X → Prop}
    (h : IsContRepresentableBiorder r) : IsBicontinuousRel r := by
  obtain ⟨u, v, hu, hv, huv⟩ := h
  exact isBicontinuousRel_of_continuous_lt hu hv huv.rel_iff

/-- Rescaling a jointly continuous biorder representation into $(0, 1)$ while preserving continuity
of both scales. -/
theorem IsContRepresentableBiorder.exists_Ioo {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] {r : A → X → Prop}
    (h : IsContRepresentableBiorder r) :
    ∃ u : A → ℝ, ∃ v : X → ℝ, Continuous u ∧ Continuous v ∧
      (∀ a, u a ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ x, v x ∈ Set.Ioo (0 : ℝ) 1) ∧
      RepresentsBiorder r u v := by
  obtain ⟨u, v, hu, hv, huv⟩ := h
  exact ⟨unitOpenScale ∘ u, unitOpenScale ∘ v, continuous_unitOpenScale.comp hu,
    continuous_unitOpenScale.comp hv, fun a ↦ unitOpenScale_mem_Ioo (u a),
    fun x ↦ unitOpenScale_mem_Ioo (v x), huv.unitOpenScale_comp⟩

/-- Flipping a jointly continuously representable biorder preserves joint continuous
representability. -/
theorem IsContRepresentableBiorder.flip {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] {r : A → X → Prop}
    (h : IsContRepresentableBiorder r) : IsContRepresentableBiorder (flip r) := by
  obtain ⟨u, v, hu, hv, huv⟩ := h
  exact ⟨_, _, hv.neg, hu.neg, huv.flip⟩

/-- Converse invariance of `Order.IsContRepresentableBiorder` under `flip`. -/
@[simp, grind =] theorem isContRepresentableBiorder_flip_iff {A X : Type*}
    [TopologicalSpace A] [TopologicalSpace X] {r : A → X → Prop} :
    IsContRepresentableBiorder (flip r) ↔ IsContRepresentableBiorder r :=
  ⟨fun h ↦ h.flip, fun h ↦ h.flip⟩

end ContinuousBiorderRepresentations

/-! ### Doignon--Ducamp--Falmagne strict density and Nakamura joint density -/

section DensityAndCountableQuotients

variable {A X : Type*}

/-- A subset $M \subseteq A \oplus X$ is strictly dense for $r : A \to X \to \mathrm{Prop}$ (in the
sense of Doignon--Ducamp--Falmagne) if every pair $r(a, x)$ is witnessed by some $m \in M$
satisfying either $m = \mathrm{inr}\,x'$ with $r(a, x') \wedge x' \precsim^{**} x$ or
$m = \mathrm{inl}\,a'$ with $a \precsim^* a' \wedge r(a', x)$. -/
def IsStrictlyDenseBiorder (r : A → X → Prop) (M : Set (A ⊕ X)) : Prop :=
  ∀ ⦃a : A⦄ ⦃x : X⦄, r a x → ∃ m ∈ M,
    (∃ x' : X, m = Sum.inr x' ∧ r a x' ∧ weakRightTrace r x' x) ∨
      (∃ a' : A, m = Sum.inl a' ∧ weakLeftTrace r a a' ∧ r a' x)

/-- Definitional equality expanding `Order.IsStrictlyDenseBiorder`. -/
theorem isStrictlyDenseBiorder_def (r : A → X → Prop) (M : Set (A ⊕ X)) :
    IsStrictlyDenseBiorder r M = ∀ ⦃a : A⦄ ⦃x : X⦄, r a x → ∃ m ∈ M,
      (∃ x' : X, m = Sum.inr x' ∧ r a x' ∧ weakRightTrace r x' x) ∨
        (∃ a' : A, m = Sum.inl a' ∧ weakLeftTrace r a a' ∧ r a' x) := by rfl

/-- Pointwise characterization of `Order.IsStrictlyDenseBiorder`. -/
@[grind =] theorem isStrictlyDenseBiorder_iff {r : A → X → Prop} {M : Set (A ⊕ X)} :
    IsStrictlyDenseBiorder r M ↔ ∀ ⦃a : A⦄ ⦃x : X⦄, r a x → ∃ m ∈ M,
      (∃ x' : X, m = Sum.inr x' ∧ r a x' ∧ weakRightTrace r x' x) ∨
        (∃ a' : A, m = Sum.inl a' ∧ weakLeftTrace r a a' ∧ r a' x) := by rfl

/-- Enlarging $M \subseteq M'$ preserves `Order.IsStrictlyDenseBiorder`. -/
theorem IsStrictlyDenseBiorder.mono {r : A → X → Prop} {M M' : Set (A ⊕ X)}
    (hsub : M ⊆ M') (hM : IsStrictlyDenseBiorder r M) : IsStrictlyDenseBiorder r M' := by
  intro a x hax
  obtain ⟨m, hm, hw⟩ := hM hax
  exact ⟨m, hsub hm, hw⟩

/-- A pair of subsets $A^* \subseteq A$ and $X^* \subseteq X$ is jointly dense for
$r : A \to X \to \mathrm{Prop}$ (in the sense of Nakamura) if every pair $r(a, x)$ admits
$a' \in A^*$ and $x' \in X^*$ such that $a \precsim^* a'$, $r(a', x')$, and
$x' \precsim^{**} x$. -/
def IsJointlyDenseBiorder (r : A → X → Prop) (AStar : Set A) (XStar : Set X) : Prop :=
  ∀ ⦃a : A⦄ ⦃x : X⦄, r a x → ∃ a' ∈ AStar, ∃ x' ∈ XStar,
    weakLeftTrace r a a' ∧ r a' x' ∧ weakRightTrace r x' x

/-- Definitional equality expanding `Order.IsJointlyDenseBiorder`. -/
theorem isJointlyDenseBiorder_def (r : A → X → Prop) (AStar : Set A) (XStar : Set X) :
    IsJointlyDenseBiorder r AStar XStar = ∀ ⦃a : A⦄ ⦃x : X⦄, r a x →
      ∃ a' ∈ AStar, ∃ x' ∈ XStar, weakLeftTrace r a a' ∧ r a' x' ∧ weakRightTrace r x' x := by rfl

/-- Pointwise characterization of `Order.IsJointlyDenseBiorder`. -/
@[grind =] theorem isJointlyDenseBiorder_iff {r : A → X → Prop} {AStar : Set A} {XStar : Set X} :
    IsJointlyDenseBiorder r AStar XStar ↔ ∀ ⦃a : A⦄ ⦃x : X⦄, r a x →
      ∃ a' ∈ AStar, ∃ x' ∈ XStar, weakLeftTrace r a a' ∧ r a' x' ∧ weakRightTrace r x' x := by rfl

/-- Enlarging $A^* \subseteq A^{*\prime}$ and $X^* \subseteq X^{*\prime}$ preserves
`Order.IsJointlyDenseBiorder`. -/
theorem IsJointlyDenseBiorder.mono {r : A → X → Prop} {A₁ A₂ : Set A} {X₁ X₂ : Set X}
    (hA : A₁ ⊆ A₂) (hX : X₁ ⊆ X₂) (h : IsJointlyDenseBiorder r A₁ X₁) :
    IsJointlyDenseBiorder r A₂ X₂ := by
  intro a x hax
  obtain ⟨a', ha', x', hx', haa', ha'x', hx'x⟩ := h hax
  exact ⟨a', hA ha', x', hX hx', haa', ha'x', hx'x⟩

/-- Flipping a jointly dense pair $(A^*, X^*)$ for $r$ yields a jointly dense pair $(X^*, A^*)$
for `flip r`. -/
theorem IsJointlyDenseBiorder.flip {r : A → X → Prop} {AStar : Set A} {XStar : Set X}
    (h : IsJointlyDenseBiorder r AStar XStar) :
    IsJointlyDenseBiorder (flip r) XStar AStar := by
  intro x a hxa
  obtain ⟨a', ha', x', hx', haa', ha'x', hx'x⟩ := h hxa
  exact ⟨x', hx', a', ha', weakLeftTrace_flip.mpr hx'x, ha'x', weakRightTrace_flip.mpr haa'⟩

/-- If $(A^*, X^*)$ is jointly dense for $r$, then the left injection $\mathrm{inl}(A^*)$ alone is
strictly dense for $r$. -/
theorem IsJointlyDenseBiorder.isStrictlyDenseBiorder_inl {r : A → X → Prop}
    {AStar : Set A} {XStar : Set X} (h : IsJointlyDenseBiorder r AStar XStar) :
    IsStrictlyDenseBiorder r (Sum.inl '' AStar) := by
  intro a x hax
  obtain ⟨a', ha', _, _, haa', ha'x', hx'x⟩ := h hax
  exact ⟨Sum.inl a', ⟨a', ha', rfl⟩, Or.inr ⟨a', rfl, haa', r_of_r_of_weakRightTrace ha'x' hx'x⟩⟩

/-- If $(A^*, X^*)$ is jointly dense for $r$, then the right injection $\mathrm{inr}(X^*)$ alone is
strictly dense for $r$. -/
theorem IsJointlyDenseBiorder.isStrictlyDenseBiorder_inr {r : A → X → Prop}
    {AStar : Set A} {XStar : Set X} (h : IsJointlyDenseBiorder r AStar XStar) :
    IsStrictlyDenseBiorder r (Sum.inr '' XStar) := by
  intro a x hax
  obtain ⟨_, _, x', hx', haa', ha'x', hx'x⟩ := h hax
  exact ⟨Sum.inr x', ⟨x', hx', rfl⟩, Or.inl ⟨x', rfl, r_of_weakLeftTrace_of_r haa' ha'x', hx'x⟩⟩

/-- If $(A^*, X^*)$ is jointly dense for $r$, then $\mathrm{inl}(A^*) \cup \mathrm{inr}(X^*)$ is
strictly dense for $r$. -/
theorem IsJointlyDenseBiorder.isStrictlyDenseBiorder_union {r : A → X → Prop}
    {AStar : Set A} {XStar : Set X} (h : IsJointlyDenseBiorder r AStar XStar) :
    IsStrictlyDenseBiorder r (Sum.inl '' AStar ∪ Sum.inr '' XStar) :=
  h.isStrictlyDenseBiorder_inl.mono Set.subset_union_left

/-- When both $A$ and $X$ are countable, the full carriers $(A, X)$ form a countable jointly dense
pair for any relation $r : A \to X \to \mathrm{Prop}$. -/
theorem exists_countable_isJointlyDenseBiorder_of_countable (r : A → X → Prop)
    [Countable A] [Countable X] :
    ∃ AStar : Set A, ∃ XStar : Set X,
      AStar.Countable ∧ XStar.Countable ∧ IsJointlyDenseBiorder r AStar XStar :=
  ⟨Set.univ, Set.univ, Set.countable_univ, Set.countable_univ, fun a x hax ↦
    ⟨a, Set.mem_univ a, x, Set.mem_univ x, weakLeftTrace_refl r a, hax, weakRightTrace_refl r x⟩⟩

/-- If the left trace quotient $A / {\sim^*}$ is countable, choosing one representative from each
left-trace equivalence class produces a countable strictly dense subset of $A \oplus X$. -/
theorem exists_countable_isStrictlyDenseBiorder_of_countable_leftQuotient
    (r : A → X → Prop) [Countable (LeftTraceQuotient r)] :
    ∃ M : Set (A ⊕ X), M.Countable ∧ IsStrictlyDenseBiorder r M := by
  let f : LeftTraceQuotient r → A ⊕ X := fun q ↦ Sum.inl q.out
  refine ⟨Set.range f, Set.countable_range f, fun a x hax ↦ ?_⟩
  let q : LeftTraceQuotient r := ⟦a⟧
  have hmk : (⟦q.out⟧ : LeftTraceQuotient r) = ⟦a⟧ := Quotient.out_eq q
  have heqv : leftTraceEquiv r q.out a := leftTraceQuotient_mk_eq_mk.mp hmk
  obtain ⟨h1, h2⟩ := leftTraceEquiv_iff.mp heqv
  exact ⟨f q, ⟨q, rfl⟩, Or.inr ⟨q.out, rfl, h2, r_of_weakLeftTrace_of_r h1 hax⟩⟩

/-- If the right trace quotient $X / {\sim^{**}}$ is countable, choosing one representative from
each right-trace equivalence class produces a countable strictly dense subset of $A \oplus X$. -/
theorem exists_countable_isStrictlyDenseBiorder_of_countable_rightQuotient
    (r : A → X → Prop) [Countable (RightTraceQuotient r)] :
    ∃ M : Set (A ⊕ X), M.Countable ∧ IsStrictlyDenseBiorder r M := by
  let f : RightTraceQuotient r → A ⊕ X := fun q ↦ Sum.inr q.out
  refine ⟨Set.range f, Set.countable_range f, fun a x hax ↦ ?_⟩
  let q : RightTraceQuotient r := ⟦x⟧
  have hmk : (⟦q.out⟧ : RightTraceQuotient r) = ⟦x⟧ := Quotient.out_eq q
  have heqv : rightTraceEquiv r q.out x := rightTraceQuotient_mk_eq_mk.mp hmk
  obtain ⟨h1, h2⟩ := rightTraceEquiv_iff.mp heqv
  exact ⟨f q, ⟨q, rfl⟩, Or.inl ⟨q.out, rfl, r_of_r_of_weakRightTrace hax h2, h1⟩⟩

end DensityAndCountableQuotients

end Order
