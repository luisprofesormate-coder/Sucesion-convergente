# Sucesion-convergenteimport Mathlib

open Filter Topology

/-- (⇒) Convergente implica de Cauchy, con ε-N explícito. -/
theorem conv_imp_cauchy (a : ℕ → ℝ) (L : ℝ)
    (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, |a n - a m| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (by linarith)
  refine ⟨N, fun n hn m hm => ?_⟩
  have h1 := abs_lt.mp (hN n hn)
  have h2 := abs_lt.mp (hN m hm)
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- (⇐) y (⇒) juntos: el criterio de Cauchy en ℝ.
    La dirección (⇐) usa la completitud de ℝ. -/
theorem cauchy_iff_converge (a : ℕ → ℝ) :
    CauchySeq a ↔ ∃ L, Tendsto a atTop (𝓝 L) :=
  ⟨cauchySeq_tendsto_of_complete, fun ⟨_, h⟩ => h.cauchySeq⟩

/-- Versión con la definición ε-N de Mathlib. -/
example (a : ℕ → ℝ) :
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, dist (a n) (a m) < ε) ↔
      ∃ L, Tendsto a atTop (𝓝 L) := by
  rw [← Metric.cauchySeq_iff]
  exact cauchy_iff_converge a
