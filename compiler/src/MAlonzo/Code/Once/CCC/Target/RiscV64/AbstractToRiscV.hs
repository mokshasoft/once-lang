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

module MAlonzo.Code.Once.CCC.Target.RiscV64.AbstractToRiscV where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Integer.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.Arith.CmpOp
import qualified MAlonzo.Code.Once.Arith.Machine.ThreeAddr
import qualified MAlonzo.Code.Once.CCC.Codegen.SigOpCall
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.CCC.Target.RiscV64.RegSigop
import qualified MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax
import qualified MAlonzo.Code.Once.Float.Word
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Float.Dyadic
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Spec.Word
import qualified MAlonzo.Code.Once.Target.GpOrder
import qualified MAlonzo.Code.Once.Target.RiscV64.PhysReg
import qualified MAlonzo.Code.Once.Target.Symbol
import qualified MAlonzo.Code.Once.Target.SymbolFresh
import qualified MAlonzo.Code.Once.Type

-- Once.CCC.Target.RiscV64.AbstractToRiscV.IntW.fromℤ
d_fromℤ_12 :: Integer -> Integer
d_fromℤ_12
  = coe MAlonzo.Code.Once.Spec.Word.d_fromℤ_22 (coe (64 :: Integer))
-- Once.CCC.Target.RiscV64.AbstractToRiscV.IntW.modulus
d_modulus_14 :: Integer
d_modulus_14
  = coe
      MAlonzo.Code.Once.Spec.Word.d_modulus_12 (coe (64 :: Integer))
-- Once.CCC.Target.RiscV64.AbstractToRiscV.slot-to-disp
d_slot'45'to'45'disp_16 :: Integer -> Integer
d_slot'45'to'45'disp_16 v0
  = coe
      mulInt (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slot'45'size_102)
-- Once.CCC.Target.RiscV64.AbstractToRiscV.room-code
d_room'45'code_20 ::
  Integer -> [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_room'45'code_20 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sub_18
         (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
         (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
         (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_s2_36))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_li_38
            (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46)
            (coe
               MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slots_104 (coe v0)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bgeu'45'fwd_56
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_call'45'sym_80
                  (coe
                     MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_local'45'1_58)
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
-- Once.CCC.Target.RiscV64.AbstractToRiscV.fits-or-out
d_fits'45'or'45'out_24 ::
  Bool ->
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10] ->
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_fits'45'or'45'out_24 v0 v1
  = if coe v0
      then coe v1
      else coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_call'45'sym_80
                (coe
                   MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.CCC.Target.RiscV64.AbstractToRiscV.room-fits?
d_room'45'fits'63'_28 :: Integer -> Bool
d_room'45'fits'63'_28 v0
  = coe
      ltInt
      (coe
         MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slots_104 (coe v0))
      (coe
         MAlonzo.Code.Once.Spec.Word.d_modulus_12 (coe (64 :: Integer)))
-- Once.CCC.Target.RiscV64.AbstractToRiscV.out-code
d_out'45'code_36 ::
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_out'45'code_36
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_lla'45'sym_44
         (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
         (coe
            MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_call'45'sym_80
            (coe
               MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.CCC.Target.RiscV64.AbstractToRiscV.part
d_part_38 ::
  Bool ->
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10] ->
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_part_38 v0 v1 = if coe v0 then coe v1 else coe d_out'45'code_36
-- Once.CCC.Target.RiscV64.AbstractToRiscV.heap-room
d_heap'45'room_42 ::
  Integer -> [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_heap'45'room_42 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_lla'45'sym_44
         (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
         (coe
            MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_ld_12
            (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
            (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
            (coe (0 :: Integer)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sub_18
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_s2_36))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_li_38
                  (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46)
                  (coe
                     MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slots_104 (coe v0)))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bgeu'45'fwd_56
                     (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
                     (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_call'45'sym_80
                        (coe
                           MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_local'45'1_58)
                        (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))
-- Once.CCC.Target.RiscV64.AbstractToRiscV.stack-room
d_stack'45'room_46 ::
  Integer -> [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_stack'45'room_46 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_lla'45'sym_44
         (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
         (coe
            MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_ld_12
            (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
            (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
            (coe (0 :: Integer)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sub_18
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_li_38
                  (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46)
                  (coe
                     MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slots_104 (coe v0)))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bgeu'45'fwd_56
                     (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
                     (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_call'45'sym_80
                        (coe
                           MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_local'45'1_58)
                        (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))
-- Once.CCC.Target.RiscV64.AbstractToRiscV.heap-code
d_heap'45'code_50 ::
  Integer -> [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_heap'45'code_50 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> coe
             d_part_38 (coe d_room'45'fits'63'_28 (coe v0))
             (coe d_heap'45'room_42 (coe v0))
-- Once.CCC.Target.RiscV64.AbstractToRiscV.stack-code
d_stack'45'code_54 ::
  Integer -> [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_stack'45'code_54 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> coe
             d_part_38 (coe d_room'45'fits'63'_28 (coe v0))
             (coe d_stack'45'room_46 (coe v0))
-- Once.CCC.Target.RiscV64.AbstractToRiscV.lower-slow
d_lower'45'slow_58 ::
  Bool ->
  Integer ->
  Integer -> [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_lower'45'slow_58 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         d_fits'45'or'45'out_24 (coe v0)
         (coe d_room'45'code_20 (coe addInt (coe v1) (coe v2))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_li_38
            (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46)
            (coe
               MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slots_104 (coe v2)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sub_18
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46)
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_lla'45'sym_44
                  (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
                  (coe
                     MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sd_14
                     (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46)
                     (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
                     (coe (0 :: Integer)))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_local'45'2_62)
                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
-- Once.CCC.Target.RiscV64.AbstractToRiscV.push-room
d_push'45'room_66 ::
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_push'45'room_66
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bltu'45'fwd2_64
         (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_s2_36)
         (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_call'45'sym_80
            (coe
               MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_local'45'2_62)
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.CCC.Target.RiscV64.AbstractToRiscV.top-code
d_top'45'code_68 ::
  Integer -> [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_top'45'code_68 v0
  = coe
      d_part_38 (coe d_room'45'fits'63'_28 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sub_18
            (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
            (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
            (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_s2_36))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_li_38
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46)
               (coe
                  MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slots_104 (coe v0)))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bgeu'45'fwd_56
                  (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
                  (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_call'45'sym_80
                     (coe
                        MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_local'45'1_58)
                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
-- Once.CCC.Target.RiscV64.AbstractToRiscV.fits-code
d_fits'45'code_72 ::
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_fits'45'code_72
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_lla'45'sym_44
         (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
         (coe
            MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_ld_12
            (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
            (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
            (coe (0 :: Integer)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bgeu'45'fwd_56
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_s2_36))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_call'45'sym_80
                  (coe
                     MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_local'45'1_58)
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
-- Once.CCC.Target.RiscV64.AbstractToRiscV.lower-room-c
d_lower'45'room'45'c_74 ::
  Bool ->
  Integer ->
  Integer -> [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_lower'45'room'45'c_74 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_lla'45'sym_44
         (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
         (coe
            MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_ld_12
            (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
            (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
            (coe (0 :: Integer)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sub_18
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_li_38
                  (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46)
                  (coe
                     MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slots_104 (coe v2)))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bgeu'45'fwd2_60
                     (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
                     (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46))
                  (coe d_lower'45'slow_58 (coe v0) (coe v1) (coe v2))))))
-- Once.CCC.Target.RiscV64.AbstractToRiscV.lower-room
d_lower'45'room_82 ::
  Integer ->
  Integer -> [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_lower'45'room_82 v0 v1
  = coe
      d_lower'45'room'45'c_74
      (coe d_room'45'fits'63'_28 (coe addInt (coe v0) (coe v1))) (coe v0)
      (coe v1)
-- Once.CCC.Target.RiscV64.AbstractToRiscV.lower-out
d_lower'45'out_88 ::
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_lower'45'out_88
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_lla'45'sym_44
         (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
         (coe
            MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_call'45'sym_80
            (coe
               MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_lla'45'sym_44
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
               (coe
                  MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.CCC.Target.RiscV64.AbstractToRiscV.lower-pick
d_lower'45'pick_90 ::
  Bool ->
  Integer ->
  Integer -> [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_lower'45'pick_90 v0 v1 v2
  = if coe v0
      then coe d_lower'45'room_82 (coe v1) (coe v2)
      else coe d_lower'45'out_88
-- Once.CCC.Target.RiscV64.AbstractToRiscV.lower-code
d_lower'45'code_100 ::
  Integer ->
  Integer -> [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_lower'45'code_100 v0 v1
  = coe
      d_lower'45'pick_90 (coe d_room'45'fits'63'_28 (coe v1)) (coe v0)
      (coe v1)
-- Once.CCC.Target.RiscV64.AbstractToRiscV.room-code′
d_room'45'code'8242'_106 ::
  Integer ->
  Integer -> [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_room'45'code'8242'_106 v0 v1
  = case coe v1 of
      0 -> coe d_heap'45'code_50 (coe v0)
      _ -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_lower'45'code_100 (coe v0) (coe v1))
             (coe d_heap'45'code_50 (coe v0))
-- Once.CCC.Target.RiscV64.AbstractToRiscV.start-tail
d_start'45'tail_114 ::
  Integer ->
  Integer -> [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_start'45'tail_114 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_addi_34
         (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
         (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
         (coe
            MAlonzo.Code.Data.Integer.Base.d_'45'__260
            (coe
               MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slots_104 (coe v0))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_li_38
            (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46)
            (coe
               MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slots_104 (coe v1)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sub_18
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46)
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
               (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_lla'45'sym_44
                  (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
                  (coe
                     MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sd_14
                     (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46)
                     (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
                     (coe (0 :: Integer)))
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
-- Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for
d_reg'45'for_124 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
d_reg'45'for_124 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56
        -> coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t0_42
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58
        -> coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_a0_18
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v1
        -> coe
             MAlonzo.Code.Once.Target.GpOrder.du_at_90
             MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_gp'45'order_60 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.RiscV64.AbstractToRiscV.ext-move
d_ext'45'move_128 ::
  Bool -> [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_ext'45'move_128 v0
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_mv_46
                (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_a1_20)
                (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_a0_18))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_mv_46
                   (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_a0_18)
                   (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t0_42))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      else coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_mv_46
                (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_a0_18)
                (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t0_42))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.CCC.Target.RiscV64.AbstractToRiscV.SigOpLower.sigop-code
d_sigop'45'code_132 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_sigop'45'code_132 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.CCC.Codegen.SigOpCall.du_sigop'45'code_26
      (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_call'45'sym_80)
      (coe d_ext'45'move_128) v3 v4 v5
-- Once.CCC.Target.RiscV64.AbstractToRiscV.SigOpLower.sigop-code-ext
d_sigop'45'code'45'ext_134 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_External_250 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'code'45'ext_134 = erased
-- Once.CCC.Target.RiscV64.AbstractToRiscV.SigOpLower.sigop-code-int
d_sigop'45'code'45'int_136 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_Internal_224 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'code'45'int_136 = erased
-- Once.CCC.Target.RiscV64.AbstractToRiscV.sigop-code
d_sigop'45'code_144 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_sigop'45'code_144 ~v0 ~v1 ~v2 = du_sigop'45'code_144
du_sigop'45'code_144 ::
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
du_sigop'45'code_144
  = coe
      MAlonzo.Code.Once.CCC.Codegen.SigOpCall.du_sigop'45'code_26
      (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_call'45'sym_80)
      (coe d_ext'45'move_128)
-- Once.CCC.Target.RiscV64.AbstractToRiscV.sigop-code-int
d_sigop'45'code'45'int_156 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_Internal_224 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'code'45'int_156 = erased
-- Once.CCC.Target.RiscV64.AbstractToRiscV.sigop-code-ext
d_sigop'45'code'45'ext_168 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_External_250 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'code'45'ext_168 = erased
-- Once.CCC.Target.RiscV64.AbstractToRiscV.regs-of
d_regs'45'of_170 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784] ->
  Maybe [MAlonzo.Code.Once.Arith.Machine.ThreeAddr.T_Opnd_138]
d_regs'45'of_170 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v0)
      (:) v1 v2
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786 v3
               -> coe
                    MAlonzo.Code.Data.Maybe.Base.du_map_64
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.Arith.Machine.ThreeAddr.C_rg_140
                          (coe d_reg'45'for_124 (coe v3))))
                    (d_regs'45'of_170 (coe v2))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788 v3 v4
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790 v3
               -> coe
                    MAlonzo.Code.Data.Maybe.Base.du_map_64
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe MAlonzo.Code.Once.Arith.Machine.ThreeAddr.C_li_142 (coe v3)))
                    (d_regs'45'of_170 (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.RiscV64.AbstractToRiscV.rsigop-or
d_rsigop'45'or_188 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 ->
  Maybe [MAlonzo.Code.Once.Arith.Machine.ThreeAddr.T_Opnd_138] ->
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_rsigop'45'or_188 ~v0 ~v1 v2 v3 v4 = du_rsigop'45'or_188 v2 v3 v4
du_rsigop'45'or_188 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 ->
  Maybe [MAlonzo.Code.Once.Arith.Machine.ThreeAddr.T_Opnd_138] ->
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
du_rsigop'45'or_188 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Once.CCC.Target.RiscV64.RegSigop.du_rsigop'45'riscv_84
             (coe v0) (coe v3) (coe v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_unimp_84)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.RiscV64.AbstractToRiscV.place-setup
d_place'45'setup_200 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3732 ->
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_place'45'setup_200 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3734 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_lla'45'sym_44
                (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
                (coe
                   MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.RiscV64.AbstractToRiscV.place-base
d_place'45'base_202 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3732 ->
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8
d_place'45'base_202 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3734 v1
        -> coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736 v1 v2
        -> coe d_reg'45'for_124 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738 v1
        -> coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.RiscV64.AbstractToRiscV.place-off
d_place'45'off_206 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3732 -> Integer
d_place'45'off_206 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3734 v1
        -> coe d_slot'45'to'45'disp_16 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736 v1 v2
        -> coe d_slot'45'to'45'disp_16 (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738 v1
        -> coe d_slot'45'to'45'disp_16 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.RiscV64.AbstractToRiscV.cmpBr
d_cmpBr_214 ::
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  Bool ->
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.CCC.Label.T_Label_28 ->
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_cmpBr_214 v0 v1 v2 v3 v4
  = case coe v0 of
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'lt_8
        -> if coe v1
             then coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bge_54 (coe v2)
                       (coe v3) (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             else coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_blt_52 (coe v2)
                       (coe v3) (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'le_10
        -> if coe v1
             then coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_blt_52 (coe v3)
                       (coe v2) (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             else coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bge_54 (coe v3)
                       (coe v2) (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'gt_12
        -> if coe v1
             then coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bge_54 (coe v3)
                       (coe v2) (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             else coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_blt_52 (coe v3)
                       (coe v2) (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'ge_14
        -> if coe v1
             then coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_blt_52 (coe v2)
                       (coe v3) (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             else coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bge_54 (coe v2)
                       (coe v3) (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'eq_16
        -> if coe v1
             then coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bne_50 (coe v2)
                       (coe v3) (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             else coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_beq_48 (coe v2)
                       (coe v3) (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.Arith.CmpOp.C_c'45'ne_18
        -> if coe v1
             then coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_beq_48 (coe v2)
                       (coe v3) (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             else coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bne_50 (coe v2)
                       (coe v3) (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.RiscV64.AbstractToRiscV.cmpBrO
d_cmpBrO_288 ::
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  Bool ->
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  MAlonzo.Code.Once.CCC.Label.T_Label_28 ->
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_cmpBrO_288 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786 v5
        -> coe
             d_cmpBr_214 (coe v0) (coe v1) (coe v2)
             (coe d_reg'45'for_124 (coe v5)) (coe v4)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_unimp_84)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790 v5
        -> case coe v5 of
             0 -> coe
                    d_cmpBr_214 (coe v0) (coe v1) (coe v2)
                    (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_zero_10) (coe v4)
             _ -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_li_38
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t3_48) (coe v5))
                    (coe
                       d_cmpBr_214 (coe v0) (coe v1) (coe v2)
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t3_48) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.RiscV64.AbstractToRiscV.compile-abstract
d_compile'45'abstract_326 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_compile'45'abstract_326 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3762 v1 v2
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3742 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_mv_46
                       (coe d_reg'45'for_124 (coe v2)) (coe d_reg'45'for_124 (coe v3)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3744 v3
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe d_place'45'setup_200 (coe v3))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_ld_12
                          (coe d_reg'45'for_124 (coe v2)) (coe d_place'45'base_202 (coe v3))
                          (coe d_place'45'off_206 (coe v3)))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3746 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_addi_34
                       (coe d_reg'45'for_124 (coe v2))
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                       (coe d_slot'45'to'45'disp_16 (coe v3)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_3748 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_addi_34
                       (coe d_reg'45'for_124 (coe v2)) (coe d_reg'45'for_124 (coe v3))
                       (coe d_slot'45'to'45'disp_16 (coe v4)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_3750 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_li_38
                       (coe d_reg'45'for_124 (coe v2)) (coe v3))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'const_3756 v3 v4 v5
               -> case coe v4 of
                    MAlonzo.Code.Once.Type.C_fits'45'int_26
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_li_38
                              (coe d_reg'45'for_124 (coe v2))
                              (coe
                                 MAlonzo.Code.Once.Spec.Word.d_fromℤ_22 (coe (64 :: Integer))
                                 (coe v5)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    MAlonzo.Code.Once.Type.C_fits'45'float_28
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_li_38
                              (coe d_reg'45'for_124 (coe v2))
                              (coe
                                 MAlonzo.Code.Once.Float.Word.d_round_58
                                 (coe MAlonzo.Code.Once.Spec.Float.Dyadic.d_binary64_52) (coe v5)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_3758 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_lla_42
                       (coe d_reg'45'for_124 (coe v2)) (coe v3))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3764 v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_place'45'setup_200 (coe v2))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sd_14
                   (coe d_reg'45'for_124 (coe v1)) (coe d_place'45'base_202 (coe v2))
                   (coe d_place'45'off_206 (coe v2)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3766
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_ld_12
                (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
                (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_s1_34)
                (coe
                   MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slot'45'size_102))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_addi_34
                   (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                   (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                   (coe
                      MAlonzo.Code.Data.Integer.Base.d_'45'__260
                      (coe
                         MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slot'45'size_102)))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_jalr_72
                      (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_ra_12)
                      (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
                      (coe (0 :: Integer)))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3772 v1 v2 v3
        -> coe
             du_sigop'45'code_144
             (coe
                MAlonzo.Code.Once.SigOp.Info.du_sigop'45'owner_274
                (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v3)))
             (coe
                MAlonzo.Code.Once.CCC.Codegen.SigOpCall.du_block'45'answer_10
                (coe MAlonzo.Code.Once.SigOp.Info.d_conB_122 (coe v3)))
             (MAlonzo.Code.Once.Target.Symbol.d_once'45'symbol'45'path_74
                (coe MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v3)))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3774
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_mv_46
                (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_s1_34)
                (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t0_42))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3776 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_mv_46
                (coe d_reg'45'for_124 (coe v1))
                (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_s2_36))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_addi_34
                   (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_s2_36)
                   (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_s2_36)
                   (coe
                      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slots_104 (coe v2)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3778 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_898
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sltu_26
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_a0_18)
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_zero_10)
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_a0_18))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'z_900
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_seqz_30
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_a0_18)
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_a0_18))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'dead_902 v2
               -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'bit_904 v2
               -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_910 v2 v3 v4 v5 v6
               -> coe
                    du_rsigop'45'or_188 (coe v4) (coe d_reg'45'for_124 (coe v6))
                    (coe d_regs'45'of_170 (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3670 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_label_86
                       (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v2)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3672 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_j_74
                       (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v2)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3674 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_ld_12
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t0_42)
                       (coe (0 :: Integer)))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_beq_48
                          (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
                          (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_zero_10)
                          (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v2)))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3676 v2 v3 v4
               -> case coe v2 of
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'tag_888 v5
                      -> if coe v3
                           then coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_beq_48
                                     (coe d_reg'45'for_124 (coe v5))
                                     (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_zero_10)
                                     (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                           else coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bne_50
                                     (coe d_reg'45'for_124 (coe v5))
                                     (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_zero_10)
                                     (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'cmp_890 v5 v6 v7
                      -> coe
                           d_cmpBrO_288 (coe v5) (coe v3) (coe d_reg'45'for_124 (coe v6))
                           (coe v7) (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4))
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'zf_892 v5
                      -> if coe v3
                           then coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bne_50
                                     (coe d_reg'45'for_124 (coe v5))
                                     (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_zero_10)
                                     (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                           else coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_beq_48
                                     (coe d_reg'45'for_124 (coe v5))
                                     (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_zero_10)
                                     (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'mem_894 v5 v6
                      -> if coe v3
                           then coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_ld_12
                                     (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t3_48)
                                     (coe d_reg'45'for_124 (coe v5))
                                     (coe d_slot'45'to'45'disp_16 (coe v6)))
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_beq_48
                                        (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t3_48)
                                        (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_zero_10)
                                        (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                           else coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_ld_12
                                     (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t3_48)
                                     (coe d_reg'45'for_124 (coe v5))
                                     (coe d_slot'45'to'45'disp_16 (coe v6)))
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_bne_50
                                        (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t3_48)
                                        (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_zero_10)
                                        (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v2 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_label_86
                       (coe MAlonzo.Code.Once.CCC.Label.C_callee_34 (coe v2)))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_addi_34
                          (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                          (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                          (coe
                             MAlonzo.Code.Data.Integer.Base.d_'45'__260
                             (coe
                                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slots_104 (coe v3))))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sd_14
                             (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_ra_12)
                             (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                             (coe
                                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slots_104 (coe v3)))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3680 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_ld_12
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_ra_12)
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                       (coe
                          MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slots_104 (coe v2)))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_addi_34
                          (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                          (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                          (coe
                             MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slots_104
                             (coe addInt (coe (1 :: Integer)) (coe v2))))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_ret_76)
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3682 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_addi_34
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                       (coe
                          MAlonzo.Code.Data.Integer.Base.d_'45'__260
                          (coe
                             MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slot'45'size_102)))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_jal_70
                          (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_ra_12)
                          (coe
                             MAlonzo.Code.Once.CCC.Label.C_callee_34
                             (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v2))))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3684 v2 v3
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe
                       d_fits'45'or'45'out_24
                       (coe d_room'45'fits'63'_28 (coe addInt (coe v2) (coe v3)))
                       (coe d_room'45'code_20 (coe addInt (coe v2) (coe v3))))
                    (coe d_start'45'tail_114 (coe v2) (coe v3))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3686
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_call'45'sym_80
                       (coe
                          MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'leave'45'symbol_164))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3688 v2
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe d_push'45'room_66)
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_addi_34
                          (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                          (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                          (coe
                             MAlonzo.Code.Data.Integer.Base.d_'45'__260
                             (coe
                                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slot'45'size_102)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sd_14
                             (coe d_reg'45'for_124 (coe v2))
                             (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                             (coe (0 :: Integer)))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3690 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_ld_12
                       (coe d_reg'45'for_124 (coe v2))
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                       (coe (0 :: Integer)))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_addi_34
                          (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                          (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                          (coe
                             MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slot'45'size_102))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3692 v2 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_ld_12
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
                       (coe d_reg'45'for_124 (coe v2))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slots_104 (coe v3)))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_beqz'45'fwd3_66
                          (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44))
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32
                          (coe d_push'45'room_66)
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_addi_34
                                (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                                (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                                (coe
                                   MAlonzo.Code.Data.Integer.Base.d_'45'__260
                                   (coe
                                      MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slot'45'size_102)))
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                (coe
                                   MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sd_14
                                   (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t1_44)
                                   (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                                   (coe (0 :: Integer)))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                   (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_local'45'3_68)
                                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3694 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_addi_34
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                       (coe
                          MAlonzo.Code.Data.Integer.Base.d_'45'__260
                          (coe
                             MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slot'45'size_102)))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sd_14
                          (coe d_reg'45'for_124 (coe v2))
                          (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                          (coe (0 :: Integer)))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3696 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_addi_34
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                       (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_sp_14)
                       (coe
                          MAlonzo.Code.Data.Integer.Base.d_'45'__260
                          (coe
                             MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slot'45'size_102)))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_jal_70
                          (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_ra_12)
                          (coe
                             MAlonzo.Code.Once.CCC.Label.C_callee_34
                             (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v2))))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3782 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3784 v1
        -> coe
             d_room'45'code'8242'_106
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45'h_3726 (coe v1))
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45's_3728 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3786 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v1
        -> let v2 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v3 v4
                  -> coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe d_top'45'code_68 (coe v4))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_mv_46
                             (coe d_reg'45'for_124 (coe v3))
                             (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_s2_36))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_addi_34
                                (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_s2_36)
                                (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_s2_36)
                                (coe
                                   MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.d_slots_104
                                   (coe v4)))
                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_922
                  -> coe d_fits'45'code_72
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v3
                  -> coe d_top'45'code_68 (coe v3)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'link_926 v3 v4
                  -> coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe
                          d_place'45'setup_200
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738 (coe v4)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_ld_12
                             (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46)
                             (coe
                                d_place'45'base_202
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738 (coe v4)))
                             (coe
                                d_place'45'off_206
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738 (coe v4))))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sd_14
                                (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46)
                                (coe d_reg'45'for_124 (coe v3))
                                (coe
                                   d_slot'45'to'45'disp_16
                                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3790)))
                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'next_928 v3 v4
                  -> coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe
                          d_place'45'setup_200
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738 (coe v4)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_ld_12
                             (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46)
                             (coe d_reg'45'for_124 (coe v3))
                             (coe
                                d_slot'45'to'45'disp_16
                                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3790)))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sd_14
                                (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46)
                                (coe
                                   d_place'45'base_202
                                   (coe
                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738
                                      (coe v4)))
                                (coe
                                   d_place'45'off_206
                                   (coe
                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738
                                      (coe v4))))
                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                _ -> coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.RiscV64.AbstractToRiscV.compile-trace
d_compile'45'trace_496 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_compile'45'trace_496 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_compile'45'abstract_326 (coe v1))
             (coe d_compile'45'trace_496 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.RiscV64.AbstractToRiscV.compile-trace-cnt
d_compile'45'trace'45'cnt_502 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_compile'45'trace'45'cnt_502 ~v0 v1 v2
  = du_compile'45'trace'45'cnt_502 v1 v2
du_compile'45'trace'45'cnt_502 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_compile'45'trace'45'cnt_502 v0 v1
  = case coe v1 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v1)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe du_compile'45'trace'45'cnt_502 (coe v0) (coe v3)))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe d_compile'45'abstract_326 (coe v2))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe du_compile'45'trace'45'cnt_502 (coe v0) (coe v3))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.RiscV64.AbstractToRiscV.compile-trace-cnt-agrees
d_compile'45'trace'45'cnt'45'agrees_526 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_compile'45'trace'45'cnt'45'agrees_526 = erased
