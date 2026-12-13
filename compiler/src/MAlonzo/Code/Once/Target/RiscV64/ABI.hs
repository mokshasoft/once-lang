{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.Target.RiscV64.ABI where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Once.Spec.ABI
import qualified MAlonzo.Code.Once.Target.RiscV64.PhysReg

-- Once.Target.RiscV64.ABI.GPR
d_GPR_8 = ()
data T_GPR_8
  = C_zero_10 | C_ra_12 | C_sp_14 | C_gp_16 | C_tp_18 | C_t0_20 |
    C_t1_22 | C_t2_24 | C_s0_26 | C_s1_28 | C_a0_30 | C_a1_32 |
    C_a2_34 | C_a3_36 | C_a4_38 | C_a5_40 | C_a6_42 | C_a7_44 |
    C_s2_46 | C_s3_48 | C_s4_50 | C_s5_52 | C_s6_54 | C_s7_56 |
    C_s8_58 | C_s9_60 | C_s10_62 | C_s11_64 | C_t3_66 | C_t4_68 |
    C_t5_70 | C_t6_72
-- Once.Target.RiscV64.ABI.gprIx
d_gprIx_74 :: T_GPR_8 -> Integer
d_gprIx_74 v0
  = case coe v0 of
      C_zero_10 -> coe (0 :: Integer)
      C_ra_12 -> coe (1 :: Integer)
      C_sp_14 -> coe (2 :: Integer)
      C_gp_16 -> coe (3 :: Integer)
      C_tp_18 -> coe (4 :: Integer)
      C_t0_20 -> coe (5 :: Integer)
      C_t1_22 -> coe (6 :: Integer)
      C_t2_24 -> coe (7 :: Integer)
      C_s0_26 -> coe (8 :: Integer)
      C_s1_28 -> coe (9 :: Integer)
      C_a0_30 -> coe (10 :: Integer)
      C_a1_32 -> coe (11 :: Integer)
      C_a2_34 -> coe (12 :: Integer)
      C_a3_36 -> coe (13 :: Integer)
      C_a4_38 -> coe (14 :: Integer)
      C_a5_40 -> coe (15 :: Integer)
      C_a6_42 -> coe (16 :: Integer)
      C_a7_44 -> coe (17 :: Integer)
      C_s2_46 -> coe (18 :: Integer)
      C_s3_48 -> coe (19 :: Integer)
      C_s4_50 -> coe (20 :: Integer)
      C_s5_52 -> coe (21 :: Integer)
      C_s6_54 -> coe (22 :: Integer)
      C_s7_56 -> coe (23 :: Integer)
      C_s8_58 -> coe (24 :: Integer)
      C_s9_60 -> coe (25 :: Integer)
      C_s10_62 -> coe (26 :: Integer)
      C_s11_64 -> coe (27 :: Integer)
      C_t3_66 -> coe (28 :: Integer)
      C_t4_68 -> coe (29 :: Integer)
      C_t5_70 -> coe (30 :: Integer)
      C_t6_72 -> coe (31 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.RiscV64.ABI.fromGprIx
d_fromGprIx_76 :: Integer -> Maybe T_GPR_8
d_fromGprIx_76 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_head_516
      (coe
         MAlonzo.Code.Data.List.Base.du_drop_542 (coe v0)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_zero_10)
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_ra_12)
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_sp_14)
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_gp_16)
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_tp_18)
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_t0_20)
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_t1_22)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_t2_24)
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_s0_26)
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_s1_28)
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_a0_30)
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                             (coe C_a1_32)
                                             (coe
                                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                (coe C_a2_34)
                                                (coe
                                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                   (coe C_a3_36)
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                      (coe C_a4_38)
                                                      (coe
                                                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                         (coe C_a5_40)
                                                         (coe
                                                            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                            (coe C_a6_42)
                                                            (coe
                                                               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                               (coe C_a7_44)
                                                               (coe
                                                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                  (coe C_s2_46)
                                                                  (coe
                                                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                     (coe C_s3_48)
                                                                     (coe
                                                                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                        (coe C_s4_50)
                                                                        (coe
                                                                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                           (coe C_s5_52)
                                                                           (coe
                                                                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                              (coe C_s6_54)
                                                                              (coe
                                                                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                                 (coe C_s7_56)
                                                                                 (coe
                                                                                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                                    (coe C_s8_58)
                                                                                    (coe
                                                                                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                                       (coe C_s9_60)
                                                                                       (coe
                                                                                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                                          (coe
                                                                                             C_s10_62)
                                                                                          (coe
                                                                                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                                             (coe
                                                                                                C_s11_64)
                                                                                             (coe
                                                                                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                                                (coe
                                                                                                   C_t3_66)
                                                                                                (coe
                                                                                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                                                   (coe
                                                                                                      C_t4_68)
                                                                                                   (coe
                                                                                                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                                                      (coe
                                                                                                         C_t5_70)
                                                                                                      (coe
                                                                                                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                                                         (coe
                                                                                                            C_t6_72)
                                                                                                         (coe
                                                                                                            MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))))))))))))))))))))))))))))))
-- Once.Target.RiscV64.ABI.gprIx-from
d_gprIx'45'from_82 ::
  T_GPR_8 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_gprIx'45'from_82 = erased
-- Once.Target.RiscV64.ABI.fromPhys
d_fromPhys_84 ::
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 -> T_GPR_8
d_fromPhys_84 v0
  = case coe v0 of
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_zero_10 -> coe C_zero_10
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_ra_12 -> coe C_ra_12
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14 -> coe C_sp_14
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_fp_16 -> coe C_s0_26
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_a0_18 -> coe C_a0_30
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_a1_20 -> coe C_a1_32
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_a2_22 -> coe C_a2_34
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_a3_24 -> coe C_a3_36
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_a4_26 -> coe C_a4_38
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_a5_28 -> coe C_a5_40
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_a6_30 -> coe C_a6_42
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_a7_32 -> coe C_a7_44
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_s1_34 -> coe C_s1_28
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_s2_36 -> coe C_s2_46
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_s3_38 -> coe C_s3_48
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_s4_40 -> coe C_s4_50
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t0_42 -> coe C_t0_20
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44 -> coe C_t1_22
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46 -> coe C_t2_24
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t3_48 -> coe C_t3_66
      MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t4_50 -> coe C_t4_68
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Target.RiscV64.ABI.lp64-riscv64
d_lp64'45'riscv64_86 :: MAlonzo.Code.Once.Spec.ABI.T_Convention_36
d_lp64'45'riscv64_86
  = coe
      MAlonzo.Code.Once.Spec.ABI.C_constructor_74 (coe (8 :: Integer))
      (coe C_a0_30) (coe C_a1_32) (coe C_a0_30) (coe C_sp_14)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_gp_16)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_tp_18)
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_s0_26)
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_s1_28)
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_s2_46)
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_s3_48)
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_s4_50)
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_s5_52)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_s6_54)
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_s7_56)
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_s8_58)
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe C_s9_60)
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                             (coe C_s10_62)
                                             (coe
                                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                (coe C_s11_64)
                                                (coe
                                                   MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))))))))))
      (coe (64 :: Integer)) (coe (2 :: Integer))
