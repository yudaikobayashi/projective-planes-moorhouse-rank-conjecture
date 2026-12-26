@echo off
rem random difference matrices over groups of order 20 and 28: all subnets, all stages
rem each line: generator (time-limited) piped into the rank program
"%~dp0nets4p.exe" gen ab 5 3 200 101 3000000 20 | "%~dp0nets4p.exe" rank ab 5 3 > rand_ab5_r3.txt
"%~dp0nets4p.exe" gen ab 5 4 300 102 3000000 30 | "%~dp0nets4p.exe" rank ab 5 4 > rand_ab5_r4.txt
"%~dp0nets4p.exe" gen dih 5 3 200 103 3000000 20 | "%~dp0nets4p.exe" rank dih 5 3 > rand_dih5_r3.txt
"%~dp0nets4p.exe" gen dih 5 4 200 104 3000000 30 | "%~dp0nets4p.exe" rank dih 5 4 > rand_dih5_r4.txt
"%~dp0nets4p.exe" gen ab 7 3 100 105 3000000 20 | "%~dp0nets4p.exe" rank ab 7 3 > rand_ab7_r3.txt
"%~dp0nets4p.exe" gen dih 7 3 100 106 3000000 20 | "%~dp0nets4p.exe" rank dih 7 3 > rand_dih7_r3.txt
"%~dp0nets4p.exe" gen ab 7 4 12 107 3000000 100 | "%~dp0nets4p.exe" rank ab 7 4 > rand_ab7_r4.txt
"%~dp0nets4p.exe" gen dih 7 4 12 108 3000000 60 | "%~dp0nets4p.exe" rank dih 7 4 > rand_dih7_r4.txt
"%~dp0nets4p.exe" gen ab 5 5 5 109 3000000 40 | "%~dp0nets4p.exe" rank ab 5 5 > rand_ab5_r5.txt
echo finished
