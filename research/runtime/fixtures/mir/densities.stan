data { int<lower=1> N; vector<lower=0>[N] y; }
parameters { real mu; real<lower=0> sigma; }
model {
  mu ~ logistic(0, 1);
  y ~ lognormal(mu, sigma);
}
