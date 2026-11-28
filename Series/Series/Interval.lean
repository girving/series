module

public import Interval.Interval.Complex
public import Series.Series.Basic

/-!
# `Interval` satisfies our `Series` typeclasses
-/

@[expose] public section

instance : SeriesScalar Interval where
instance : ApproxSeries Interval ℝ where
instance : ApproxSeries Interval ℂ where
