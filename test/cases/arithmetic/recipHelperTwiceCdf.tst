-- One helper called on its own result, 1 / (1 / x + 2) + 0.5. The body of the
-- inner call is compiled inside that of the outer one, and its a, y and z are
-- its own; taking the outer z for the inner one's did not terminate.
-- Task recip-helper-cdf-over-refused-on-one-signed-support.
cdf(0.0)=(0.09275613559108942, 0.0)
cdf(0.5)=(0.19146246127401312, 0.0)
cdf(0.75)=(0.38292492254802635, 0.0)
cdf(1.5)=(0.8501177152054703, 0.0)
