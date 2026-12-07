data {
  int<lower=1> N;
  vector[N] y;
  matrix[N, 2] X;
}
parameters {
  vector[2] b;
  real<lower=0> sigma;
  real shift;
}
transformed parameters {
  vector[N] eta;
  eta = X * b + shift;
}
model {
  b ~ normal(0, 1);
  sigma ~ cauchy(0, 2);
  y ~ normal(eta, sigma);
  target += -square(shift) / 2;
}
