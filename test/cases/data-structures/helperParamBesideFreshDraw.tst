-- A helper that hands its parameter on to one slot and draws the other: with
-- the parameter's slot ANY the parameter integrates out to 1, in both modes
-- (docs task tuple-cdf-named-callee-unobserved-witness-crashes-at-runtime).
-- It was refused at run time, where the inline
-- `draw v = Uniform in (\x -> (x, Uniform)) v` answered.
p((ANY, 0.5))=(1.0, 1.0)
p((ANY, 1.5)) is impossible
p((ANY, ANY))=(1.0, 0.0)
p((0.5, ANY))=(1.0, 1.0)
p((0.5, 0.5))=(1.0, 2.0)
cdf((ANY, 0.5))=(0.5, 0.0)
cdf((0.5, ANY))=(0.5, 0.0)
cdf((0.5, 0.25))=(0.125, 0.0)
cdf((ANY, ANY))=(1.0, 0.0)
