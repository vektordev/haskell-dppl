-- cdfThroughTwoStepDrawChain in slots of a tuple. The two recovered slots are not tested again,
-- but the constant between them is: at 1.9 the CDF is 0.
cdf((-0.2, (2.0, -0.2)))=(0.000367766, 0.0)
cdf((-0.2, (2.5, 1.1)))=(0.721152639, 0.0)
cdf((-0.2, (1.9, 1.1)))=(0.0, 0.0)
cdf((-0.3, (2.0, 0.7)))=(0.263886672, 0.0)
cdf((0.1, (2.0, -0.33)))=(8.2721e-05, 0.0)
cdf((ANY, (2.0, 1.1)))=(0.841344746, 0.0)
cdf((-0.2, (ANY, ANY)))=(0.857142857, 0.0)
