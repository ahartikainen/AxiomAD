data { real<lower=0> y; real<lower=0> s; }
parameters { real mu; }
model {
  mu ~ normal(0, s);
  target += normal_lpdf(mu | 0, s);
  y ~ normal(0, s);
  target += normal_lpdf(y | 0, s);
  y ~ lognormal(mu, s);
  target += lognormal_lpdf(y | mu, s);
  mu ~ cauchy(0, s);
  mu ~ logistic(0, s);
}
