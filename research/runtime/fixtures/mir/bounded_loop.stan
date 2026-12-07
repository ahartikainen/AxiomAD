data {
  int<lower=1> N;
  vector[N] y;
}
parameters {
  real<upper=3> mu;
  real<lower=0,upper=2> sigma;
  vector[N] theta;
}
model {
  mu ~ normal(0,1);
  for (i in 1:N) {
    theta[i] ~ normal(mu,sigma);
    y[i] ~ normal(theta[i],1);
  }
}
