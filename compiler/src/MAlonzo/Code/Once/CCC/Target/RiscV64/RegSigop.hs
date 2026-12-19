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

module MAlonzo.Code.Once.CCC.Target.RiscV64.RegSigop where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Data.Integer.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.String.Properties
import qualified MAlonzo.Code.Once.Arith.CmpOp
import qualified MAlonzo.Code.Once.Arith.Machine.ThreeAddr
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Target.GpOrder
import qualified MAlonzo.Code.Once.Target.RiscV64.PhysReg

-- Once.CCC.Target.RiscV64.RegSigop.imm12-bound
d_imm12'45'bound_10 :: Integer
d_imm12'45'bound_10 = coe (2048 :: Integer)
-- Once.CCC.Target.RiscV64.RegSigop.eqR
d_eqR_12 ::
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 -> Bool
d_eqR_12 v0 v1
  = coe
      MAlonzo.Code.Data.String.Properties.d__'61''61'__86
      (coe
         MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v0))
      (coe
         MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
-- Once.CCC.Target.RiscV64.RegSigop.cmpR
d_cmpR_18 ::
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_cmpR_18 v0 v1 v2 v3
  = case coe v0 of
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'lt_8
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_slt_28 (coe v1)
                (coe v2) (coe v3))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'le_10
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_slt_28 (coe v1)
                (coe v3) (coe v2))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_xori1_32 (coe v1)
                   (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'gt_12
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_slt_28 (coe v1)
                (coe v3) (coe v2))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'ge_14
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_slt_28 (coe v1)
                (coe v2) (coe v3))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_xori1_32 (coe v1)
                   (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'eq_16
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sub_18 (coe v1)
                (coe v2) (coe v3))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_seqz_30 (coe v1)
                   (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'ne_18
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sub_18 (coe v1)
                (coe v2) (coe v3))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sltu_26 (coe v1)
                   (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_zero_10) (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.RiscV64.RegSigop.arch
d_arch_56 ::
  MAlonzo.Code.Once.Arith.Machine.ThreeAddr.T_ThreeAddrArch_8
d_arch_56
  = coe
      MAlonzo.Code.Once.Arith.Machine.ThreeAddr.C_constructor_82 d_eqR_12
      (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_add_16)
      (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sub_18)
      (\ v0 v1 v2 ->
         coe
           MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_addi_34 (coe v0)
           (coe v1) (coe v2))
      (\ v0 v1 v2 ->
         coe
           MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_addi_34 (coe v0)
           (coe v1) (coe MAlonzo.Code.Data.Integer.Base.d_'45'__260 (coe v2)))
      (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_mul_20)
      (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_slli_36)
      (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_divr_22)
      (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_remr_24)
      (\ v0 v1 ->
         coe
           MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_li_38 (coe v0)
           (coe v1))
      d_cmpR_18 (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_mv_46)
      (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_unimp_84)
      (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46)
      (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t3_48)
      d_imm12'45'bound_10
-- Once.CCC.Target.RiscV64.RegSigop.reg-ops
d_reg'45'ops_74 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876
d_reg'45'ops_74
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_constructor_938
      (\ v0 v1 v2 ->
         coe
           MAlonzo.Code.Once.Arith.Machine.ThreeAddr.du_inline'63'_438
           (coe d_arch_56) v2)
      (\ v0 v1 v2 v3 ->
         coe
           MAlonzo.Code.Once.Arith.Machine.ThreeAddr.du_inlineL_428
           (coe d_arch_56) v2 v3)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      (coe MAlonzo.Code.Data.Nat.Base.d_pred_196 (coe (2 :: Integer)))
      (coe
         MAlonzo.Code.Once.Target.GpOrder.du_sclob_94
         (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_gp'45'order_60))
      (coe
         (\ v0 v1 v2 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
-- Once.CCC.Target.RiscV64.RegSigop.rsigop-riscv
d_rsigop'45'riscv_84 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [MAlonzo.Code.Once.Arith.Machine.ThreeAddr.T_Opnd_138] ->
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_rsigop'45'riscv_84 ~v0 ~v1 v2 v3 v4
  = du_rsigop'45'riscv_84 v2 v3 v4
du_rsigop'45'riscv_84 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [MAlonzo.Code.Once.Arith.Machine.ThreeAddr.T_Opnd_138] ->
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
du_rsigop'45'riscv_84 v0 v1 v2
  = coe
      MAlonzo.Code.Once.Arith.Machine.ThreeAddr.du_rsigop_484
      (coe d_arch_56) (coe v0) (coe v1) (coe v2)
