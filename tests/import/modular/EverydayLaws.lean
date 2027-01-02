import Everyday

theorem order_law : order! #[3, 1, 2] = some (.ok #[1, 2, 3]) := by cbv

theorem order_false : ¬∀ v, order! v = some (.ok v) := by refute

theorem peaks_law : peaks #[3, 1, 4, 1] = some #[3, 3, 4, 4] := by cbv

theorem peaks_false : ¬∀ v, peaks v = some v := by refute

theorem running_law : running #[3, 1, 4] = some #[3, 4, 8] := by cbv

theorem running_false : ¬∀ v, running v = some v := by refute

theorem histogram_law : histogram #[3, 1, 3, 7] 4 = some (.ok #[1, 0, 2, 0]) := by cbv

theorem histogram_false : ¬∀ v k, histogram v k = some (.ok #[]) := by refute
